module

public import CoreLean.SupW3
public import CoreLean.WalkTA6f
public import CoreLean.WalkTA7b
public import CoreLean.SupWalksStatementT

@[expose] public section

/-! # The operators `𝒟 ∈ {1, D_μ, D^*_μ}` after a walk term

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`: "the conditions on the supports, (W2)"). A walk term vanishes
where the cutoff of its first cube vanishes (`walkTerm_apply_zero`); the cutoff vanishes at the sites within the
distance `1` of the blocks of the points of `𝐁` outside `□̃⁴` (`cutoff_far_nbr`), so `𝒟` of a walk term vanishes on
these blocks (`diffSel_walk_vanish`). The difference of a function vanishing off the support of the cutoff reads the
configuration on the bonds of `□̃⁵` only (`diffSel_local`). The differences are covariant (`diffSel_cov`) and
holomorphic along the moves of the configuration (`diffSel_move_analyticAt`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks SFBounds SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The cutoff of a cube vanishes at the sites within the distance `1` of the block of a point of `𝐁` outside
`□̃⁴`.** -/
lemma cutoff_far_nbr (hM3 : 3 ≤ S.mM) (r : Cube S hM hR) {y : Bp S} (hy : y.1 ∉ enl r 4) {x : Fine}
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) {z : Fine} (hz : Blocks.dinf z x ≤ 1) :
    hWDir S hM hR hD r z = 0 := by
  by_contra h0
  have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hd := near_of_close hM hR hqt hM3 (y' := y.1) (x2 := x) (x' := z)
    (by exact_mod_cast hx.le) hz (dir_cutoff_ne_zero hM hR hD h0) (p := y.1)
    (by rw [dinf_self'' S]; push_cast; positivity)
  apply hy
  show dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S r.1
  have := sM_pos (S := S) r.1
  push_cast
  linarith

/-- **A walk term vanishes where the cutoff of its first cube vanishes.** -/
lemma walkTerm_apply_zero (Δ : Module.End ℂ (Fine → Mat)) (G : Cube S hM hR → Module.End ℂ (Fine → Mat))
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (c : ℂ) (f : Fine → Mat) {z : Fine}
    (hz : hWDir S hM hR hD q z = 0) :
    ((c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l : Module.End ℂ (Fine → Mat)) f) z = 0 := by
  rw [LinearMap.smul_apply, walkTerm_eq_first_mul, Pi.smul_apply, Module.End.mul_apply]
  change c • ((hWDir S hM hR hD q z : ℂ) • (_ : Mat)) = 0
  rw [hz, Complex.ofReal_zero, zero_smul, smul_zero]

/-- **`𝒟` of a function vanishing off the support of the cutoff of `q` vanishes on the blocks of the points of `𝐁`
outside `□̃⁴`.** -/
lemma diffSel_vanish [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S)) (𝒟 : Option (Bool × Fin 4))
    (q : Cube S hM hR) (g : Fine → Mat) (hg : ∀ z, hWDir S hM hR hD q z = 0 → g z = 0) (c' : ℂ) {y : Bp S}
    (hy : y.1 ∉ enl q 4) :
    (sourceKind (N := N) (S := S)).blk U (c' • diffSel U 𝒟 g) y = 0 := by
  refine le_antisymm ?_ ((sourceKind_isBlockNorm (N := N) (S := S)).nonneg U _ y)
  refine supSet_le_of _ _ le_rfl fun x hx => ?_
  have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
    exact_mod_cast SFBounds.dinf_lt_of_blk S (Finset.mem_coe.1 hx)
  have h0 : ∀ z, Blocks.dinf z x ≤ 1 → g z = 0 := fun z hz =>
    hg z (cutoff_far_nbr hM3 q hy hxy hz)
  have hxx : Blocks.dinf x x ≤ 1 := by rw [SFBounds.dinf_self'' S]; omega
  have hval : (c' • diffSel U 𝒟 g) x = 0 := by
    rw [Pi.smul_apply]
    rcases 𝒟 with _ | ⟨_ | _, μ⟩
    · simp [diffSel, h0 x hxx]
    · show c' • Dfw 1 U μ g x = 0
      simp [Dfw, h0 x hxx, h0 _ (dinf_add_unit x μ), Ad]
    · show c' • Dbw 1 U μ g x = 0
      simp [Dbw, h0 x hxx, h0 _ (dinf_sub_unit x μ), Ad]
  simp [hval]

/-- **`𝒟` of a function vanishing off the support of the cutoff of `q` reads the configuration on the bonds of `□̃⁵`
only.** -/
lemma diffSel_local [NeZero N] (hM3 : 3 ≤ S.mM) (U U' : Config N (SequenceAverages.N0 S)) (𝒟 : Option (Bool × Fin 4))
    (q : Cube S hM hR) (g : Fine → Mat) (hg : ∀ z, hWDir S hM hR hD q z = 0 → g z = 0)
    (hUU : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = U' μ x) :
    diffSel U 𝒟 g = diffSel U' 𝒟 g := by
  rcases 𝒟 with _ | ⟨_ | _, μ⟩
  · rfl
  · funext x
    show Dfw 1 U μ g x = Dfw 1 U' μ g x
    by_cases h : hWDir S hM hR hD q (x + unit _ μ) = 0
    · simp [Dfw, hg _ h, Ad]
    · have h1 := cutoff_bonds_tcube hM hR hD hM3 q h (p := x) (by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ)
      have h2 := cutoff_bonds_tcube hM hR hD hM3 q h (p := x + unit _ μ) (by rw [SFBounds.dinf_self'' S]; omega)
      simp only [Dfw, hUU μ x h1 h2]
  · funext x
    show Dbw 1 U μ g x = Dbw 1 U' μ g x
    by_cases h : hWDir S hM hR hD q (x - unit _ μ) = 0
    · simp [Dbw, hg _ h, Ad]
    · have h1 := cutoff_bonds_tcube hM hR hD hM3 q h (p := x - unit _ μ) (by rw [SFBounds.dinf_self'' S]; omega)
      have h2 := cutoff_bonds_tcube hM hR hD hM3 q h (p := x) (dinf_sub_unit x μ |>.trans_eq' (Blocks.dinf_comm _ _))
      have hv : U.val ⟨x, μ, false⟩ = U'.val ⟨x, μ, false⟩ := by
        show (U μ (x - unit _ μ))⁻¹ = (U' μ (x - unit _ μ))⁻¹
        rw [hUU μ (x - unit _ μ) h1 (by rw [sub_add_cancel]; exact h2)]
      simp only [Dbw, hv]

/-- **The differences are covariant.** -/
lemma diffSel_cov [NeZero N] (U : Config N (SequenceAverages.N0 S)) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (𝒟 : Option (Bool × Fin 4)) (g : Fine → Mat) :
    diffSel (U.gauge u) 𝒟 (fun x => Ad (u x) (g x)) = fun x => Ad (u x) (diffSel U 𝒟 g x) := by
  rcases 𝒟 with _ | ⟨_ | _, μ⟩
  · rfl
  · exact Dfw_gauge 1 U u μ g
  · exact Dbw_gauge 1 U u μ g

/-- **The differences are holomorphic along a complex-linear family of moves.** -/
lemma diffSel_move_analyticAt [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) (𝒟 : Option (Bool × Fin 4)) :
    AnalyticAt ℂ (fun w => eclm (diffSel (Quad.move U (v + φ w)).U 𝒟)) 0 := by
  rcases 𝒟 with _ | ⟨_ | _, μ⟩
  · show AnalyticAt ℂ (fun _ : W => eclm (1 : Module.End ℂ (Fine → Mat))) 0
    exact analyticAt_const
  · refine eclm_analyticAt fun g => ?_
    refine analyticAt_pi_iff.2 fun x => ?_
    exact Dfw_analyticAt_of_links (1 : ℂ) (U := fun w => (Quad.move U (v + φ w)).U) (f := fun _ => g)
      (move_link_analyticAt U v φ) (fun _ => analyticAt_const) μ x
  · refine eclm_analyticAt fun g => ?_
    refine analyticAt_pi_iff.2 fun x => ?_
    exact Dbw_analyticAt_of_links (1 : ℂ) (U := fun w => (Quad.move U (v + φ w)).U) (f := fun _ => g)
      (move_link_analyticAt U v φ) (fun _ => analyticAt_const) μ x

end CoreLean.WalkFamilies
