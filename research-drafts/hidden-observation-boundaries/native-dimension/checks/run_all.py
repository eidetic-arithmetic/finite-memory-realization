#!/usr/bin/env python3
"""Rebuild every certificate in a clean directory and compare exact bytes.

Python 3.10+, standard library only. Run without -O; assertions are proofs of
finite algebraic identities in the individual verifiers.
"""
from pathlib import Path
import hashlib
import os
import platform
import shutil
import subprocess
import sys
import tempfile

TASKS = [('certify_symmetry_quotient.py', 'symmetry_certificate.json'), ('certify_hankel_rank.py', 'hankel_rank_certificate.json'), ('audit_compact_receiver.py', 'compact_audit_certificate.json'), ('native_50_receiver.py', None), ('certify_50_receiver.py', 'native_50_certificate.json'), ('audit_fifty_native.py', 'fifty_native_audit_certificate.json'), ('verify_fifty_isomorphism.py', 'fifty_isomorphism_certificate.json'), ('verify_low_dimension.py', 'low_dimension_certificate.json'), ('native_25_receiver.py', None), ('certify_25_receiver.py', 'native_25_certificate.json'), ('audit_transposed_25.py', 'transposed_25_audit_certificate.json'), ('certify_inner_positive_minimum.py', 'inner_positive_minimum_certificate.json'), ('certify_twentyfive_ranks.py', 'twentyfive_rank_certificate.json'), ('native_24_receiver.py', None), ('certify_24_receiver.py', 'native_24_certificate.json'), ('audit_transposed_24.py', 'transposed_24_audit_certificate.json'), ('certify_twentyfour_ranks.py', 'twentyfour_rank_certificate.json'), ('native_21_receiver.py', None), ('certify_21_receiver.py', 'native_21_certificate.json'), ('audit_transposed_21.py', 'transposed_21_audit_certificate.json'), ('certify_inner_eight_minimum.py', 'inner_eight_positive_minimum_certificate.json'), ('certify_twentyone_ranks.py', 'twentyone_rank_certificate.json'), ('verify_next_low_dimension.py', 'next_low_dimension_certificate.json'), ('verify_polynomial_clock.py', 'polynomial_clock_certificate.json'), ('certify_finite_direction_example.py', 'finite_direction_example_certificate.json'), ('certify_singular_native_three.py', 'singular_native_three_certificate.json')]


def main():
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError('Assertions must be enabled. Run Python without -O or -OO.')
    if sys.version_info < (3, 10):
        raise RuntimeError('Python 3.10 or later is required.')
    here = Path(__file__).resolve().parent
    environment = os.environ.copy()
    environment['PYTHONHASHSEED'] = '0'
    environment['PYTHONUTF8'] = '1'
    environment.pop('PYTHONOPTIMIZE', None)
    environment.pop('PYTHONPATH', None)
    print('Receiver native-dimension certificate suite')
    print('Python ' + platform.python_version() + '; standard library only')
    print('Exact arithmetic: rational fractions and formal rational polynomials')
    print('Mode: fresh temporary directory, no precomputed JSON inputs')
    print()
    count = 0
    with tempfile.TemporaryDirectory(prefix='receiver-proof-check-') as scratch:
        fresh = Path(scratch)
        for source in here.glob('*.py'):
            shutil.copy2(source, fresh / source.name)
        for script, certificate in TASKS:
            result = subprocess.run(
                [sys.executable, '-B', script], cwd=fresh, env=environment,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, encoding='utf-8', timeout=300,
            )
            if result.returncode:
                sys.stdout.write(result.stdout)
                sys.stderr.write(result.stderr)
                raise RuntimeError(script + ' failed with exit code ' + str(result.returncode))
            if certificate:
                if script in {'verify_low_dimension.py','verify_next_low_dimension.py','verify_polynomial_clock.py'}:
                    (fresh / certificate).write_text(result.stdout, encoding='utf-8')
                generated = (fresh / certificate).read_bytes()
                expected = (here / certificate).read_bytes()
                if generated != expected:
                    raise RuntimeError(certificate + ' differs from the shipped certificate; '
                                       'inspect the proof or serialization change before accepting it.')
                digest = hashlib.sha256(generated).hexdigest()
                print('PASS ' + script)
                print('  ' + certificate + '  SHA-256 ' + digest)
                count += 1
            else:
                print('PASS ' + script + ' (diagnostic examples; universal proof is checked separately)')
            if result.stderr:
                sys.stderr.write(result.stderr)
    print()
    print('PASS: ' + str(len(TASKS)) + ' programs; ' + str(count) + ' certificates reproduced byte for byte.')
    print('The finite algebraic checks are complete. Written proofs and external theorem')
    print('dependencies are identified separately in the manuscript and SOURCES.md.')


if __name__ == '__main__':
    main()
