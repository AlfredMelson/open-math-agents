"""Test-only protocol: verify a natural pre-projection window and exact errors.
No database operations, permissions or production-reader changes here.
"""
import re
import subprocess


def pending_corrections(export, cut):
    """Return the four genuinely unprojected corrections or fail closed.

    This is deliberately tied to the exact 52-original, four-correction
    rehearsal; it must not confuse an earlier original-settlement phase with
    the new reader test, or accept a projection gap caused by missing rows.
    """
    movements = export['movements']
    outbox = export['outbox']
    originals = [m for m in movements if m['previous_movement_digest'] is None]
    corrections = [m for m in movements if m['previous_movement_digest'] is not None]
    pairs = {(m['sequence'], m['digest']) for m in movements}
    membership = {(o['movement_sequence'], o['movement_digest']) for o in outbox}
    pending = {(o['movement_sequence'], o['movement_digest']) for o in outbox
               if o['projected_at'] is None}
    expected_pending = {(m['sequence'], m['digest']) for m in corrections}
    if (export['active_cut'] != cut or len(movements) != 56 or
            len(originals) != 52 or len(corrections) != 4 or
            len(outbox) != 56 or len(pairs) != 56 or len(membership) != 56 or
            pairs != membership or len(pending) != 4 or pending != expected_pending):
        raise ValueError('not the exact unprojected ownership-correction window')
    return pending


def primary_error(stderr):
    """Match the actual PostgreSQL primary error, never its SQL context."""
    errors = []
    for line in stderr.splitlines():
        match = re.fullmatch(r'(?:psql:.*?:\s+)?ERROR:\s*(.*?)\s*', line)
        if match:
            errors.append(match.group(1))
    if len(errors) != 1 or not errors[0]:
        raise ValueError('expected exactly one PostgreSQL primary error')
    return errors[0]


def require_error(test, action, expected):
    with test.assertRaises(subprocess.CalledProcessError) as rejected:
        action()
    test.assertEqual(primary_error(rejected.exception.stderr), expected)
