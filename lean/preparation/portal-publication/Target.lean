import Mathlib

/- The greedy definitions follow TrureTuring's D5/S3/FiniteGroups/HartRowleyGreedyRefutation.lean,
   lines 175–299 at 127a4c4469f9961df7d842b65d95551a569210a7. -/

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

def HartRowleyGreedy.InvolutionPrefix (cs : CoxeterSystem M W) (w u : W) : Prop :=
  u ≠ 1 ∧ u * u = 1 ∧ cs.length w = cs.length u + cs.length (u⁻¹ * w)

def HartRowleyGreedy.Ancestor (cs : CoxeterSystem M W) (w u : W) : Prop :=
  HartRowleyGreedy.InvolutionPrefix cs w u ∧
    ∀ v, HartRowleyGreedy.InvolutionPrefix cs w v → cs.length v ≤ cs.length u

def HartRowleyGreedy.AncestorProperty (cs : CoxeterSystem M W) : Prop :=
  ∀ w, w ≠ 1 → ∃! u, HartRowleyGreedy.Ancestor cs w u

noncomputable def HartRowleyGreedy.ancestor (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs) (w : W) : W := by
  classical
  exact if hw : w = 1 then 1 else Classical.choose (h w hw)

theorem HartRowleyGreedy.ancestor_spec (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs)
    (w : W) (hw : w ≠ 1) : HartRowleyGreedy.Ancestor cs w (HartRowleyGreedy.ancestor cs h w) := by
  simp only [HartRowleyGreedy.ancestor, dif_neg hw]
  exact (Classical.choose_spec (h w hw)).1

theorem HartRowleyGreedy.ancestor_eq (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs)
    (w u : W) (hw : w ≠ 1) (hu : HartRowleyGreedy.Ancestor cs w u) : HartRowleyGreedy.ancestor cs h w = u := by
  classical
  rw [HartRowleyGreedy.ancestor, dif_neg hw]
  exact ((Classical.choose_spec (h w hw)).2 _ hu).symm

def HartRowleyGreedy.InvolutionSuffix (cs : CoxeterSystem M W) (w u : W) : Prop :=
  u ≠ 1 ∧ u * u = 1 ∧ cs.length w = cs.length (w * u⁻¹) + cs.length u

def HartRowleyGreedy.SuffixAncestor (cs : CoxeterSystem M W) (w u : W) : Prop :=
  HartRowleyGreedy.InvolutionSuffix cs w u ∧
    ∀ v, HartRowleyGreedy.InvolutionSuffix cs w v → cs.length v ≤ cs.length u

theorem HartRowleyGreedy.suffix_characterization (cs : CoxeterSystem M W) (w u : W) :
    HartRowleyGreedy.InvolutionPrefix cs w⁻¹ u⁻¹ ↔ HartRowleyGreedy.InvolutionSuffix cs w u := by
  have hsquare : u⁻¹ * u⁻¹ = 1 ↔ u * u = 1 := by
    constructor <;> intro h <;> have hi := congrArg Inv.inv h
    · simpa only [mul_inv_rev, inv_inv, inv_one] using hi
    · simpa only [mul_inv_rev, inv_one] using hi
  have hlen : cs.length (u * w⁻¹) = cs.length (w * u⁻¹) := by
    rw [← cs.length_inv (u * w⁻¹), mul_inv_rev, inv_inv]
  simp only [HartRowleyGreedy.InvolutionPrefix, HartRowleyGreedy.InvolutionSuffix, inv_ne_one, inv_inv, cs.length_inv, hsquare, hlen,
    Nat.add_comm]

theorem HartRowleyGreedy.suffix_ancestor_spec (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs)
    (w : W) (hw : w ≠ 1) :
    HartRowleyGreedy.SuffixAncestor cs w (HartRowleyGreedy.ancestor cs h w⁻¹)⁻¹ ∧
      ∀ v, HartRowleyGreedy.SuffixAncestor cs w v → v = (HartRowleyGreedy.ancestor cs h w⁻¹)⁻¹ := by
  have hiw : w⁻¹ ≠ 1 := inv_ne_one.mpr hw
  have ha := HartRowleyGreedy.ancestor_spec cs h w⁻¹ hiw
  have actual : HartRowleyGreedy.InvolutionSuffix cs w (HartRowleyGreedy.ancestor cs h w⁻¹)⁻¹ :=
    (HartRowleyGreedy.suffix_characterization cs w _).mp (by simpa only [inv_inv] using ha.1)
  refine ⟨⟨actual, ?_⟩, ?_⟩
  · intro v hv
    have hm := ha.2 v⁻¹ ((HartRowleyGreedy.suffix_characterization cs w v).mpr hv)
    simpa only [cs.length_inv] using hm
  · intro v hv
    have hvp : HartRowleyGreedy.Ancestor cs w⁻¹ v⁻¹ := by
      refine ⟨(HartRowleyGreedy.suffix_characterization cs w v).mpr hv.1, ?_⟩
      intro u hu
      have hs : HartRowleyGreedy.InvolutionSuffix cs w u⁻¹ :=
        (HartRowleyGreedy.suffix_characterization cs w u⁻¹).mp (by simpa only [inv_inv] using hu)
      simpa only [cs.length_inv] using hv.2 _ hs
    have he := HartRowleyGreedy.ancestor_eq cs h w⁻¹ v⁻¹ hiw hvp
    simpa only [inv_inv] using (congrArg Inv.inv he).symm

noncomputable def HartRowleyGreedy.suffixAncestor (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs)
    (w : W) : W := by
  classical
  exact if hw : w = 1 then 1 else Classical.choose
    (show ∃! u, HartRowleyGreedy.SuffixAncestor cs w u from
      ⟨_, (HartRowleyGreedy.suffix_ancestor_spec cs h w hw).1, (HartRowleyGreedy.suffix_ancestor_spec cs h w hw).2⟩)

theorem HartRowleyGreedy.suffixAncestor_eq (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs) (w : W) :
    HartRowleyGreedy.suffixAncestor cs h w = (HartRowleyGreedy.ancestor cs h w⁻¹)⁻¹ := by
  classical
  by_cases hw : w = 1
  · subst w
    simp only [HartRowleyGreedy.suffixAncestor, dif_pos rfl, inv_one, HartRowleyGreedy.ancestor]
    simp
  · rw [HartRowleyGreedy.suffixAncestor, dif_neg hw]
    apply (HartRowleyGreedy.suffix_ancestor_spec cs h w hw).2
    exact (Classical.choose_spec
      (show ∃! u, HartRowleyGreedy.SuffixAncestor cs w u from
        ⟨_, (HartRowleyGreedy.suffix_ancestor_spec cs h w hw).1, (HartRowleyGreedy.suffix_ancestor_spec cs h w hw).2⟩)).1

noncomputable def HartRowleyGreedy.residual (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs)
    (suffix : Bool) (w : W) : W :=
  if suffix then w * (HartRowleyGreedy.suffixAncestor cs h w)⁻¹ else (HartRowleyGreedy.ancestor cs h w)⁻¹ * w

theorem HartRowleyGreedy.residual_drop (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs)
    (suffix : Bool) (w : W) (hw : w ≠ 1) :
    cs.length (HartRowleyGreedy.residual cs h suffix w) < cs.length w := by
  cases suffix
  · have ha := (HartRowleyGreedy.ancestor_spec cs h w hw).1
    have hp : 0 < cs.length (HartRowleyGreedy.ancestor cs h w) :=
      Nat.pos_of_ne_zero (fun he => ha.1 (cs.length_eq_zero_iff.mp he))
    change cs.length ((HartRowleyGreedy.ancestor cs h w)⁻¹ * w) < cs.length w
    have he := ha.2.2
    omega
  · have ha := (HartRowleyGreedy.suffix_ancestor_spec cs h w hw).1.1
    have hp : 0 < cs.length ((HartRowleyGreedy.ancestor cs h w⁻¹)⁻¹) :=
      Nat.pos_of_ne_zero (fun he => ha.1 (cs.length_eq_zero_iff.mp he))
    have he := ha.2.2
    simp only [inv_inv] at he
    change cs.length (w * (HartRowleyGreedy.suffixAncestor cs h w)⁻¹) < cs.length w
    rw [HartRowleyGreedy.suffixAncestor_eq, inv_inv]
    omega

variable [DecidableEq W]

noncomputable def HartRowleyGreedy.greedyCount (cs : CoxeterSystem M W) (h : HartRowleyGreedy.AncestorProperty cs)
    (suffix : Bool) (w : W) : ℕ :=
  if hw : w = 1 then 0
  else HartRowleyGreedy.greedyCount cs h suffix (HartRowleyGreedy.residual cs h suffix w) + 1
termination_by cs.length w
decreasing_by exact HartRowleyGreedy.residual_drop cs h suffix w hw

/-- Hart and Rowley's tentative equality of greedy prefix and suffix counts. -/
def wishpool_target_prop : Prop :=
  ∀ (S G : Type) [Group G] [DecidableEq G] (matrix : CoxeterMatrix S)
    (cs : CoxeterSystem matrix G) (h : HartRowleyGreedy.AncestorProperty cs) (w : G),
    HartRowleyGreedy.greedyCount cs h false w = HartRowleyGreedy.greedyCount cs h true w
