from pathlib import Path
import runpy

previous = runpy.run_path(str(Path(__file__).resolve().parents[1]/'D08/run.py'))


def run():
    for row in previous['run']((0, 1, 4, 2)):
        for x in range(8):
            visits = [(i, t[1]) for i, t in enumerate(row['trace']) if t[0] == x]
            assert len(visits) == 4
            for (i, y), (j, z) in zip(visits, visits[1:]):
                assert j-i != 8
                if row['family'] == 'drift' and i >= 8:
                    assert y != z
        yield row


if __name__ == '__main__':
    previous['report'](Path(__file__).with_name('raw.jsonl'))
