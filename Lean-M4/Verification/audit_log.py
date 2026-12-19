"""Validate the evidence produced by the Lean audits and the compact smoke test."""
from pathlib import Path
import re
import sys
from lean_source import code_only


# Lean's #print command may report multiple declarations for an overloaded
# name. Check every result and require coverage of each requested name.
axiom_report = re.compile(
    r"^'(.+)' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)$", re.M)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
summaries = {
    'SingleExponentialRouteAudit': ['anchors from the joint theorem alone,', 'factor applications.'],
    'SingleExponentialPolicyAudit': ['implementation dependencies and all three selected chart sites.'],
    'SingleExponentialOfCFSGAudit': ['Verified four exact applications under GI.CFSG alone and the installed solver.'],
    'Inventory': ['Checked the single-exponential theorem, both enumeration routes and ', 'Checked the classification scope of '],
    'FactorAudit': ['Checked the internal factor deductions'],
    'CFSGCostAudit': ['project-local dependencies of GI.Enumeration.of_chief_formulas.'],
    'EnumerationJointCatalogueAudit': ['one shared triple in GI.enumeration_joint_of_cfsg.',
                                       'one shared triple in GI.Verification.enumeration_joint_of_catalogue.'],
    'JointCatalogueAudit': ['one shared triple in GI.quartic_joint_of_cfsg.',
                            'one shared triple in GI.Verification.quartic_joint_of_catalogue.'],
}


def output_error(output, results):
    if not output.strip() or re.search(r'(?:^|\s)(?:error|warning|panic):|^PANIC|\bsorryAx\b', output, re.M):
        return 'Empty report or unexpected diagnostic'
    for name, axioms in results:
        if axioms and not {x.strip() for x in axioms.split(',')} <= allowed:
            return 'Unexpected axioms for ' + name


def audit_error(src, source, output, modules):
    results = axiom_report.findall(output)
    if error := output_error(output, results):
        return error
    if src.stem == 'AxiomAudit':
        found = re.search(r'Audited [1-9]\d* theorem declarations across ([1-9]\d*) project modules', output)
        if not found or (modules and int(found[1]) != modules):
            return 'Project module count does not match the frozen sources'
    for marker in summaries.get(src.stem, ()):
        if marker not in output:
            return 'Missing audit conclusion ' + marker
    for target in re.findall(r'^\s*#print\s+axioms\s+(\S+)', code_only(source), re.M):
        if not any(name == target or name.endswith('.' + target) for name, _ in results):
            return 'Missing axiom report for ' + target


def check_smoke(output, *, series='enumeration'):
    if series not in ('quartic', 'enumeration'):
        sys.exit('Unknown catalogue smoke statement.')
    # Keep these applications distinct from the full classification target.
    for marker in ('Matched the three application statements and argument lists.',
                   f'Verified three conditional applications and their {series} bounds.'):
        if output.splitlines().count(marker) != 1:
            sys.exit('Missing or repeated compact smoke conclusion ' + marker)
    reports = axiom_report.findall(output)
    if error := output_error(output, reports):
        sys.exit('Compact smoke test failed. ' + error)
    expected = [f'GI.CatalogueSmoke.{series}_' + name for name in ('explicit', 'main', 'run')]
    if sorted(name for name, _ in reports) != expected:
        sys.exit('Expected exactly three conditional catalogue axiom reports.')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('Usage: python3 Verification/audit_log.py <CatalogueSmoke.log>')
    check_smoke(Path(sys.argv[1]).read_text())
