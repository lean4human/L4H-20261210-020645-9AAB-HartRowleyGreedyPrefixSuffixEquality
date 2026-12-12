-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.FiniteGroups.HartRowleyGreedyRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ D5.S3.FiniteGroups.HartRowleyGreedyRefutation.claim
  exact D5.S3.FiniteGroups.HartRowleyGreedyRefutation.result
