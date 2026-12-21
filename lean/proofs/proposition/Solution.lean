-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.FiniteGroups.HartRowleyGreedyRefutation

open D5.S3.FiniteGroups.HartRowleyGreedyRefutation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private theorem ancestor_eq_upstream (cs : CoxeterSystem M W)
    (hTarget : HartRowleyGreedy.AncestorProperty cs) (hUpstream : AncestorProperty cs)
    (w : W) : HartRowleyGreedy.ancestor cs hTarget w = ancestor cs hUpstream w := by
  classical
  by_cases hw : w = 1
  · simp only [HartRowleyGreedy.ancestor, ancestor, hw, ↓reduceDIte]
  · apply HartRowleyGreedy.ancestor_eq cs hTarget w _ hw
    simpa only [HartRowleyGreedy.Ancestor, Ancestor,
      HartRowleyGreedy.InvolutionPrefix, InvolutionPrefix] using ancestor_spec cs hUpstream w hw

private theorem residual_eq_upstream (cs : CoxeterSystem M W)
    (hTarget : HartRowleyGreedy.AncestorProperty cs) (hUpstream : AncestorProperty cs)
    (suffix : Bool) (w : W) :
    HartRowleyGreedy.residual cs hTarget suffix w = residual cs hUpstream suffix w := by
  simp only [HartRowleyGreedy.residual, D5.S3.FiniteGroups.HartRowleyGreedyRefutation.residual,
    HartRowleyGreedy.suffixAncestor_eq, suffixAncestor_eq, inv_inv,
    ancestor_eq_upstream cs hTarget hUpstream]

-- A bound on Coxeter length suffices to compare every recursive step.
private theorem greedyCount_eq_upstream [DecidableEq W] (cs : CoxeterSystem M W)
    (hTarget : HartRowleyGreedy.AncestorProperty cs) (hUpstream : AncestorProperty cs)
    (suffix : Bool) (fuel : ℕ) (w : W) (hLength : cs.length w ≤ fuel) :
    HartRowleyGreedy.greedyCount cs hTarget suffix w = greedyCount cs hUpstream suffix w := by
  induction fuel generalizing w with
  | zero =>
    have hw : w = 1 := cs.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hLength)
    subst w
    rw [HartRowleyGreedy.greedyCount, greedyCount]; simp
  | succ fuel ih =>
    rw [HartRowleyGreedy.greedyCount, greedyCount]
    split_ifs with hw
    · rfl
    · have hDrop := HartRowleyGreedy.residual_drop cs hTarget suffix w hw
      have hNext : cs.length (HartRowleyGreedy.residual cs hTarget suffix w) ≤ fuel := by
        omega
      rw [← residual_eq_upstream cs hTarget hUpstream suffix w, ih _ hNext]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro targetEquality
  unfold wishpool_target_prop at targetEquality
  apply result
  unfold claim
  intro S G instGroup instDecEq matrix cs h w
  have hTarget : HartRowleyGreedy.AncestorProperty cs := by
    simpa only [HartRowleyGreedy.AncestorProperty, AncestorProperty, HartRowleyGreedy.Ancestor,
      Ancestor, HartRowleyGreedy.InvolutionPrefix, InvolutionPrefix] using h
  have counts := @targetEquality S G instGroup instDecEq matrix cs hTarget w
  rw [greedyCount_eq_upstream cs hTarget h false (cs.length w) w (Nat.le_refl _),
    greedyCount_eq_upstream cs hTarget h true (cs.length w) w (Nat.le_refl _)] at counts
  exact counts
