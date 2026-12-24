module

public import CoreLean.LocalUnitsUnitV

@[expose] public section

/-! # `lem:local-units`(iii): the block norms of `𝒱_□`

The block norm of `sourceKind1` at `y` is the supremum over the block of `y` of `max_μ‖f(x, μ)‖`. For `𝒱_□𝔰`:

* `blk_source1_le_of_bonds`: if `f` vanishes off the bonds of `D` and `‖f(x, μ)‖ ≤ c` at them, the block norm is at most
  `c` at every `y` (with `unitV_value_le`, the bound `eq:one-cube` with `p = 0`);
* `unitV_van`: at the points `y` of `𝐁` outside `□̃⁴` the block norm vanishes (core l. 10044, "The supports"): at a
  bond of the block of `y` the commutator vanishes, `h_□` vanishing on its stencil (`retained_vector_commutator_stencil_zero`),
  and so does `h_□(x)`; otherwise the bond lies within `(3/4)s_j` of the centre, and so would `y`, within
  `a_{j(y)} ≤ s_j` of it. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The block norm of a source vanishing off the bonds of `D`** is at most `c` if `‖f(x, μ)‖ ≤ c` at the bonds of
`D`. -/
lemma blk_source1_le_of_bonds (U : Config N (SequenceAverages.N0 S)) (f : Form1 N (SequenceAverages.N0 S))
    (D : Set (Site (SequenceAverages.N0 S))) (hf0 : ∀ μ x, x ∉ bondsOf D μ → f μ x = 0) {c : ℝ} (hc : 0 ≤ c)
    (hval : ∀ μ x, x ∈ bondsOf D μ → ‖f μ x‖ ≤ c) (y : WalkLocal.Bp S) :
    (sourceKind1 (N := N) (S := S)).blk U f y ≤ c := by
  show retainedBlockNorm U 0 (.source 4) f y ≤ c
  apply Real.sSup_le _ hc
  rintro t ⟨x, -, rfl⟩
  refine (pi_norm_le_iff_of_nonneg hc).2 fun μ => ?_
  by_cases hx : x ∈ bondsOf D μ
  · exact hval μ x hx
  · rw [hf0 μ x hx, norm_zero]
    exact hc

/-- `𝒱_□𝔰` vanishes off the bonds of `Ω_D`. -/
lemma unitV_out {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∉ bondsOf (S.ef ⁻¹' ΩD) μ) :
    unitV (hD := hD) hme heM hG q U s μ x = 0 := by
  show (bondsOf (S.ef ⁻¹' ΩD) μ).indicator _ x = 0
  exact Set.indicator_of_notMem hx _

include hme heM in
/-- **The block norm of `𝒱_□𝔰` vanishes at the points of `𝐁` outside `□̃⁴`.** -/
lemma unitV_van {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) :
    (sourceKind1 (N := N) (S := S)).blk U (unitV (hD := hD) hme heM hG q U s) y = 0 := by
  classical
  have hs := sM_pos (S := S) q.1
  -- every bond of the block of `y` carries the value `0`
  have hzero : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ∀ μ,
      unitV (hD := hD) hme heM hG q U s μ x = 0 := by
    intro x hxy μ
    by_cases hb : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
    · rw [unitV_apply hme heM hD hG q U s μ x hb]
      -- the bond is far from the centre: `h_□` vanishes on its stencil
      have hfar : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 := by
        intro z hz
        by_contra h0
        have hxc := stencil_active_near hD hML hz h0 (w := x) (by rw [dinf_self'']; omega)
        have hscx : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
        have hsc : S.toDomSeq.sc x = S.toDomSeq.sc y.1 := SFBounds.sc_of_mem_blk S y.2 hxy
        have hdin := SFBounds.dinf_lt_of_blk S hxy
        have hpow := pow_a0_le_sM (S := S) (n := S.toDomSeq.sc y.1) (j := q.1) (by omega) hmM
        have hdist : dist (S.ef x) (S.ef y.1) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S := by
          rw [dist_ef_le_dinf]
          exact mul_le_mul_of_nonneg_right hdin.le (eta_pos (k := S.k) S.Lpos).le
        apply hy
        show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
        have t := dist_triangle (S.ef y.1) (S.ef x) (cubeC hM hR (q := q))
        rw [dist_comm] at hdist
        push_cast
        linarith
      have hx0 : hWDir S hM hR hD q x = 0 := hfar x (by
        show Blocks.dinf x x ≤ 2 * S.L * S.L ^ (q.1 : ℕ)
        rw [dinf_self'']
        exact Nat.zero_le _)
      rw [retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRM (hn_of_mM S hmM) U _ μ x hfar, hx0,
        Complex.ofReal_zero, zero_smul, sub_zero]
    · exact unitV_out hme heM hD hG q U s μ x hb
  show retainedBlockNorm U 0 (.source 4) (unitV (hD := hD) hme heM hG q U s) y = 0
  apply le_antisymm
  · apply Real.sSup_le _ le_rfl
    rintro t ⟨x, hx, rfl⟩
    have : (fun i => unitV (hD := hD) hme heM hG q U s i x) = 0 := funext fun i => hzero x hx i
    rw [this, norm_zero]
  · exact Real.sSup_nonneg fun t ⟨x, _, ht⟩ => ht ▸ norm_nonneg _

omit [NeZero N] in
/-- **The field block norm vanishes** at `y` if the field vanishes at the sites of the cube `{|· − y|_∞ < a_{j(y)}}`
and at their forward neighbours. -/
lemma field_blk_zero (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Form1 N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S)
    (hz : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ∀ i, u i x = 0 ∧ ∀ μ, u i (x + unit _ μ) = 0) :
    retainedBlockNorm U β (.field 4) u y = 0 := by
  have hD : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ∀ j : Fin 4 × Fin 4,
      Dfw (SequenceAverages.a0 S : ℂ) U j.2 (u j.1) x = 0 := by
    intro x hx j
    obtain ⟨h1, h2⟩ := hz x hx j.1
    simp [Dfw, h1, h2 j.2, Ad]
  have hzero : ∀ s₁ s₂ : Set ℝ, (∀ t ∈ s₁, t = 0) → (∀ t ∈ s₂, t = 0) → sSup s₁ + sSup s₂ = 0 := by
    intro s₁ s₂ h₁ h₂
    have e₁ : sSup s₁ = 0 :=
      le_antisymm (Real.sSup_le (fun t ht => (h₁ t ht).le) le_rfl) (Real.sSup_nonneg fun t ht => (h₁ t ht).ge)
    have e₂ : sSup s₂ = 0 :=
      le_antisymm (Real.sSup_le (fun t ht => (h₂ t ht).le) le_rfl) (Real.sSup_nonneg fun t ht => (h₂ t ht).ge)
    rw [e₁, e₂, add_zero]
  change sSup _ + sSup _ = 0
  refine hzero _ _ ?_ ?_
  · rintro t ⟨x, hx, rfl⟩
    have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      have := SFBounds.dinf_lt_of_blk S hx
      exact_mod_cast this
    have h1 : (fun i => u i x) = 0 := funext fun i => (hz x hxy i).1
    have h2 : (fun j : Fin 4 × Fin 4 => Dfw (SequenceAverages.a0 S : ℂ) U j.2 (u j.1) x) = 0 :=
      funext fun j => hD x hxy j
    rw [h1, h2]
    simp
  · rintro t ⟨j, x, x', γ, hx, hx', -, -, rfl⟩
    dsimp only
    rw [hD x' hx' j, hD x hx j]
    simp [Ad]

include hme heM in
/-- **The block norm of `𝒰_□𝔰 = h_□v` vanishes at the points of `𝐁` outside `□̃⁴`**: `h_□` vanishes at the sites of
their cubes and at the neighbours (`near_of_cube_meets`). -/
lemma unitU_van {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) :
    (fieldKind1 (N := N) (S := S) β).blk U (unitU (hD := hD) hme heM hG q U s) y = 0 := by
  have hs := sM_pos (S := S) q.1
  have hfar : ∀ x w0, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x w0 ≤ 1 →
      hWDir S hM hR hD q w0 = 0 := by
    intro x w0 hx hw0
    by_contra h0
    have h := (near_of_cube_meets hme heM hD hq y hx h0 hw0).1
    apply hy
    show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  refine field_blk_zero U β _ y fun x hx i => ⟨?_, fun μ => ?_⟩
  · show ((hWDir S hM hR hD q x : ℝ) : ℂ) • (_ : Mat) = 0
    rw [hfar x x hx (by rw [dinf_self'']; omega), Complex.ofReal_zero, zero_smul]
  · show ((hWDir S hM hR hD q (x + unit _ μ) : ℝ) : ℂ) • (_ : Mat) = 0
    have h1 : Blocks.dinf x (x + unit _ μ) ≤ 1 := by
      rw [Blocks.dinf_comm]
      exact dinf_add_unit x μ
    rw [hfar x _ hx h1, Complex.ofReal_zero, zero_smul]

omit [NeZero N] in
/-- `D_𝐔(1_Xψ)(x, μ) = D_𝐔ψ(x, μ)` if `x, x + e_μ ∈ X`. -/
lemma D0L_dfw_rest {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (ψ : Site n → Mat) (X : Set (Site n)) (μ : Fin 4)
    (x : Site n) (hx : x ∈ X) (hx' : x + unit n μ ∈ X) :
    D0L a U (fun z => @ite _ (z ∈ X) (Classical.propDecidable _) (ψ z) 0) μ x = D0L a U ψ μ x := by
  show Dfw a U μ (fun z => @ite _ (z ∈ X) (Classical.propDecidable _) (ψ z) 0) x = Dfw a U μ ψ x
  simp only [Dfw, hx, hx', ite_true]

omit [NeZero N] in
open Classical in
/-- **The current `D^*_𝐔K + D_𝐔ψ + p` at `(x, μ)` reads `(K, ψ, p)` at `x` and its neighbours**: it is unchanged by
the restriction to a set `X` containing them. -/
lemma current_rest_eq (U : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (X : Set (Site (SequenceAverages.N0 S)))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ X) (hxm : ∀ ν, x - unit _ ν ∈ X)
    (hxp : ∀ ν, x + unit _ ν ∈ X) :
    landauDivergenceCurrent U (fun μ ν z => if z ∈ X then K μ ν z else 0) (fun z => if z ∈ X then ψ z else 0)
        (fun μ z => if z ∈ X then p μ z else 0) μ x = landauDivergenceCurrent U K ψ p μ x := by
  simp only [landauDivergenceCurrent, Pi.add_apply, Ds2, D0, Dfw, Dbw, hx, hxm, hxp, ite_true]

/-- **`h_□f_𝔰` reads `𝔰` on `□̃⁴` only**: at a site where `h_□ ≠ 0` the current `D^*_𝐔K + D_𝐔ψ + p` reads `𝔰` at the
site and its neighbours, which lie within `3s_j` of the centre (`near_of_h_ne`). -/
lemma HL_fSource_rest (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) (fSource U ((divKind (N := N) (S := S) β).rest (enl q 4) s)) =
      HL (hWDir S hM hR hD q) (fSource U s) := by
  classical
  have hs := sM_pos (S := S) q.1
  obtain ⟨K, ψ, p⟩ := s
  have e1 := fSource_eq U (fun μ ν x => if x ∈ enl q 4 then K μ ν x else 0)
    (fun x => if x ∈ enl q 4 then ψ x else 0) (fun μ x => if x ∈ enl q 4 then p μ x else 0)
  have e2 := fSource_eq U K ψ p
  have hr : (divKind (N := N) (S := S) β).rest (enl q 4) (K, ψ, p) =
      ((fun μ ν x => if x ∈ enl q 4 then K μ ν x else 0), (fun x => if x ∈ enl q 4 then ψ x else 0),
        (fun μ x => if x ∈ enl q 4 then p μ x else 0)) := rfl
  rw [hr, e1, e2]
  funext μ x
  show ((hWDir S hM hR hD q x : ℝ) : ℂ) • landauDivergenceCurrent U (fun μ ν x => if x ∈ enl q 4 then K μ ν x else 0)
      (fun x => if x ∈ enl q 4 then ψ x else 0) (fun μ x => if x ∈ enl q 4 then p μ x else 0) μ x =
    ((hWDir S hM hR hD q x : ℝ) : ℂ) • landauDivergenceCurrent U K ψ p μ x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  have hin : ∀ w, Blocks.dinf w x ≤ 1 → w ∈ enl q 4 := fun w hw => by
    have h := near_of_h_ne hD h0 hw
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hx : x ∈ enl q 4 := hin x (by rw [dinf_self'']; omega)
  have hxm : ∀ ν, x - unit _ ν ∈ enl q 4 := fun ν => hin _ (by
    have h := dinf_add_unit (x - unit _ ν) ν
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    exact h)
  have hxp : ∀ ν, x + unit _ ν ∈ enl q 4 := fun ν => hin _ (dinf_add_unit x ν)
  rw [current_rest_eq U K ψ p (enl q 4) μ x hx hxm hxp]

end WalkFamilies
end CoreLean

end
