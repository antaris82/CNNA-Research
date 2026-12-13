"""Paper-release policy regression tests; no production event writes."""
import unittest
import paper_scope as p

REV = 'a'*64
IDENT = ('anchor_closure_v2', 'complete')
GREEN = {'revision': REV, 'classification': 'native_complete', 'obligations': {}, 'note': 'Native exact claim.'}
MIXED = {'revision': REV, 'classification': 'open_proof_obligation', 'obligations': {'CL-1': 'Exact extension.'}, 'note': 'Mixed.'}


class PaperScopeTests(unittest.TestCase):
    def assess(self, entry=None, changes=None, links=None, rev=REV, review='released', ident=IDENT):
        return p.assessment('P1', rev, review, ident, {'P1': entry} if entry else {},
                            links or {}, changes or {})[0]

    def test_native_requires_review_identity_and_current_classification(self):
        self.assertEqual(self.assess(GREEN), 'released')
        self.assertEqual(self.assess(), 'awaiting_paper_classification')
        self.assertEqual(self.assess(GREEN, rev='b'*64), 'awaiting_paper_classification')
        self.assertEqual(self.assess(GREEN, review='awaiting_countercheck'), 'awaiting_catalogue_review')
        self.assertEqual(self.assess(GREEN, ident=('content_only', 'incomplete')), 'paper_evidence_incomplete')
        self.assertEqual(self.assess(GREEN, review='conflict'), 'conflict')
        self.assertEqual(self.assess(GREEN, review='source_mismatch'), 'source_mismatch')

    def test_mixed_never_promoted_by_candidate_or_task_closure(self):
        self.assertEqual(self.assess(MIXED), 'missing_proof_obligation')
        for state in ('open', 'partial', 'candidate_accepted', 'resolved_pending_review', 'verified'):
            self.assertEqual(self.assess(MIXED, {'CL-1': {'status': state}}), 'open_proof_obligation')
        self.assertEqual(self.assess(MIXED, {'CL-1': {'status': 'closed'}}), 'awaiting_paper_reassessment')

    def test_new_canonical_task_blocks_previous_green(self):
        self.assertEqual(self.assess(GREEN, {'CL-2': {'status': 'open'}}, {'CL-2': 'New task'}),
                         'open_proof_obligation')
        self.assertEqual(self.assess(GREEN, {'CL-2': {'status': 'closed'}}, {'CL-2': 'Resolved task'}),
                         'released')

    def test_open_extension_is_not_required_proof(self):
        ext = dict(GREEN, extensions={'CL-2': {'target': 'Stronger statement', 'reason': 'Outside the proved hypothesis.'}})
        links = {'CL-2': 'Stronger statement'}
        tasks = {'CL-2': {'status': 'open', 'description': 'Stronger statement'}}
        self.assertEqual(self.assess(ext, tasks, links), 'released')
        self.assertEqual(self.assess(ext, tasks), 'released')
        self.assertEqual(self.assess(ext, {}, links), 'missing_proof_obligation')
        self.assertEqual(self.assess(ext, tasks, {'CL-2': 'Changed target'}), 'awaiting_paper_classification')
        self.assertEqual(self.assess(ext, tasks, links, rev='b'*64), 'open_proof_obligation')
        self.assertEqual(self.assess(ext, tasks, links, review='not_released'), 'not_released')
        self.assertEqual(self.assess(ext, tasks, links, review='awaiting_countercheck'), 'awaiting_catalogue_review')
        self.assertEqual(self.assess(ext, dict(tasks, **{'CL-3': {'status': 'open'}}),
                                    dict(links, **{'CL-3': 'New required task'})), 'open_proof_obligation')
        direct = {'CL-2': {'status': 'open', 'description': 'Stronger statement', 'target_kind': 'record'}}
        self.assertEqual(self.assess(ext, direct, links), 'awaiting_paper_classification')

    def test_legacy_multi_profile_links(self):
        self.assertEqual(p.profile_ids('P51;P52'), {'P51', 'P52'})
        self.assertEqual(p.profile_ids('P13-P16'), {'P13', 'P14', 'P15', 'P16'})
        self.assertEqual(p.profile_ids('DOT:F060; P07/P08'), {'P07', 'P08'})


if __name__ == '__main__':
    unittest.main()
