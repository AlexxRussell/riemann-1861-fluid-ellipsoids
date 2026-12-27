"""Validate the stock declaration graph exported by Audit.lean."""
from pathlib import Path
import sys

allowed = {'Quot.sound', 'propext', 'Classical.choice'}


def need(cond, why):
    if not cond:
        raise ValueError(why)


def load_graph(data):
    nodes, theorems, modules, used = {}, set(), {}, set()
    total = None
    rows = data.splitlines()
    need(rows and rows[-1] == 'END', 'Audit is incomplete')
    for row in rows[:-1]:
        kind, name, *values = row.split('\t')
        if kind in {'DECL','THEOREM'}:
            need(name not in nodes,'Duplicate local declaration '+name)
            nodes[name] = set(values)
            if kind == 'THEOREM':
                theorems.add(name)
        elif kind == 'MODULE':
            need(name not in modules,'Duplicate module')
            modules[name] = int(values[0])
        elif kind == 'VISITED':
            need(total is None,'Duplicate count')
            total = int(name)
        elif kind == 'AXIOMS':
            need(not used,'Duplicate axiom list')
            used = {name,*values}
        else:
            raise ValueError('Unknown record '+kind)
    need(total and total >= len(nodes) == sum(modules.values()), 'Declaration count mismatch')
    need(used == allowed,'Unexpected or missing axioms '+str(used))
    for name,deps in nodes.items():
        need(deps <= nodes.keys(),'Dangling local dependency '+name)
    print('Rebuilt modules', modules)
    print('Local declarations',len(nodes),'including',len(theorems),'theorem declarations')
    print('Transitive kernel declarations visited',total)
    print('Axioms from the full graph',', '.join(sorted(used)))
    return nodes, theorems, modules


def closure(graph, root):
    todo, seen = [root], {root}
    for _ in range(len(graph)):
        if not todo:
            break
        unseen = graph[todo.pop()] - seen
        seen.update(unseen)
        todo.extend(unseen)
    need(not todo,'Incomplete dependency walk')
    return seen


def check(data, queries=(), *, full=True):
    graph, thms, modules = load_graph(data)
    for name in queries:
        need(name in thms, 'Expected a theorem declaration for '+name)

    def route(root, required, excluded=()):
        used = closure(graph, root)
        must = {'Ellipsoid.' + n for n in required}
        banned = {'Ellipsoid.' + n for n in excluded}
        need(must | banned <= thms, 'Unknown theorem in the audit specification '+str((must|banned)-thms))
        need(must <= used, 'Missing '+str(must-used)+' from '+root)
        need(not banned & used, 'Unexpected dependence of '+root+' on '+str(banned & used))
        print('PASS',root,'uses',len(used)-1,'other local declarations')
        print('    includes',', '.join(required))
        if excluded:
            print('    excludes',', '.join(excluded))

    common = ['R_dup','rot_curvature','grav_smooth']
    segment = ['riemann','strict_minimum','minimum_exists','Level.compare']
    route('fluid_ellipsoids_question_10',common+segment+['gravity_midpoint'])
    route('fluid_ellipsoids_parameter_map',['bijection','jacobian_negative','stationary_iff_phi'])
    if not full:
        return
    lifted = ['Germs.'+n for n in ('normal_inverse','ordered_near_sphere',
                                  'continuation_injective','continuation_surjective',
                                  'equal_axis_anchor','local_inverse')]
    forbidden = segment+['bijection','rise_on_unit']
    route('Ellipsoid.Germs.real_continuation',common+lifted+['gravity_midpoint','escape_bound'],
          forbidden)
    route('Ellipsoid.CMean.count_via_complex_analysis',
          common+lifted+['escape_bound','CMean.directional_extension',
                         'CMean.log_curvature_imaginary','CMean.shape_hessian_imaginary'],
          forbidden+['gravity_midpoint','shape_level','shape_hessian','jacobian_negative',
                     'Germs.real_continuation'])
    route('riemann_article_7_equations',
          ['riemann','article7_stationary','partialDensity_identity'])
    route('Ellipsoid.quantitative_jacobian',
          ['quantitative_hessian','virial','jacobian_identity'])
    route('Ellipsoid.Germs.four_turn_lift',
          ['Germs.ramified_series','Germs.normal_inverse','Germs.approach_sphere'])
    route('Ellipsoid.both_chambers', ['riemann','physical_scale','physical_swap'])
    route('Ellipsoid.article9_both', ['both_chambers','centralH_formula','article9_physical'])
    route('Ellipsoid.Germs.inverse_extension', ['Germs.complex_inverse','Germs.ordered_continuous'])
    route('Ellipsoid.Germs.global_homeomorphism', ['Germs.ordered_phi','Germs.ordered_continuous'])
    route('Ellipsoid.Germs.connected_domain', ['Germs.preimage_via_ordered','Germs.ordered_continuous'])
    route('Ellipsoid.Germs.compact_preimages', ['Germs.preimage_via_ordered','Germs.ordered_continuous'])
    route('Ellipsoid.gap_at_stationary', ['virial','gravity_below_sphere','sphere_value'])
    route('Ellipsoid.concave_log_gravity', ['CMean.log_curvature_imaginary'], ['gravity_midpoint'])
    route('Ellipsoid.Germs.holomorphic_ray', ['Germs.complex_inverse','Germs.ramified_series',
                                             'Germs.regular_series','Germs.smooth_cPhi'])
    print('PASS dependency audit')


if __name__=='__main__':
    check(Path(sys.argv[1]).read_text())

