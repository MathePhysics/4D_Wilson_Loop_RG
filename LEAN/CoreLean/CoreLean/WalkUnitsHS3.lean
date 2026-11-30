/-
`lem:walk-units`(ii) for `ζF𝒟λ` on the given sequence (BALABAN_CORE.tex), and the two steps shared by the Hölder bounds
of the given sequence.

* `sup_shift`: a bound `Σ_z C_1(j(y(x)))e^{-(7/8)δd(y(x), z)}ν_z` at a site `x` within `2a_{j(y)}` of `y`, both blocks in
  `ptsQ`, is at most `Σ_z C_1(j(y) + 2)e^{(7/8)δ(8L+2)}e^{-(7/8)δd(y, z)}ν_z` (`dF_cube_le`, `dF_bc_le`, `ptsQ_scale`);
* `units_ii_assemble`: for an operator `AU` at `𝐔` which is `Ad_u` of an operator `AV` at `V` applied to `Ad_u⁻¹μ` where
  `ζ ≠ 0`, the Hölder norm with the transports of `𝐔` by the frame bound transferred by `S_level_H` plus
  `12Lα₁` times a bound of `‖ζAUμ‖` (`holderNorm_cmp_end`, the paths of the pairs which enter lying in the
  Dirichlet domain by `tilde_mem_cubeD`);
* `units_ii_FD_S`: `‖ζF𝒟μ‖^{(j(y))}_β` with the transports of `𝐔`, from `holder_FD` and `units_i_S`.
-/
import CoreLean.WalkUnitsHF

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **The sup bound at a site near `y`, in terms of `y`.** -/
lemma sup_shift (hM3 : 3 ≤ S.mM) (T : SeqDom) {δ α₁ m1 : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α₁) (hm10 : 0 ≤ m1)
    {y x : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (hbx : bc S.toDomSeq x ∈ ptsQ hM hR (q := q)) (hdx : (dinf x y : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y)
    (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z) {A : ℝ}
    (hA : A ≤ ∑ z ∈ ptsQ hM hR (q := q), Cu1 T N δ α₁ m1 ((S.toDomSeq).sc (bc S.toDomSeq x)) *
      (Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z)) :
    A ≤ ∑ z ∈ ptsQ hM hR (q := q), (Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y + 2) *
      Real.exp (7 / 8 * δ * (8 * S.L + 2))) * (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    push_cast
    nlinarith
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hsbx := ptsQ_scale hM hR hq hM3 hbx
  have hCu := Cu1_mono T N (δ := δ) hα0 hm10 (j := (S.toDomSeq).sc y + 2) le_rfl
  have hCx := Cu1_mono T N (δ := δ) hα0 hm10 (j := (S.toDomSeq).sc (bc S.toDomSeq x))
    (j' := (S.toDomSeq).sc y + 2) (by omega)
  have hdF : ∀ z, S.dF y z ≤ (8 * S.L + 2) + S.dF (bc S.toDomSeq x) z := fun z => by
    have t1 := S.dF_triangle y x z
    have t2 := S.dF_triangle x (bc S.toDomSeq x) z
    have t3 := dF_cube_le (S := S) hRMS hdx
    have t4 := dF_bc_le (S := S) x
    linarith
  refine hA.trans (Finset.sum_le_sum fun z _ => ?_)
  have he : Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) ≤
      Real.exp (7 / 8 * δ * (8 * S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y z)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hdF z) (by positivity : (0 : ℝ) ≤ 7 / 8 * δ)
    linarith
  have hν' := hν0 z
  calc Cu1 T N δ α₁ m1 ((S.toDomSeq).sc (bc S.toDomSeq x)) *
        (Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z)
      ≤ Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y + 2) *
        ((Real.exp (7 / 8 * δ * (8 * S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y z))) * ν z) :=
        mul_le_mul hCx.2 (mul_le_mul_of_nonneg_right he hν') (by positivity) hCu.1
    _ = _ := by ring

set_option maxHeartbeats 25600000 in
/-- **The assembly of the Hölder bounds on the given sequence**: `eq:unit-conversion` and `S_level_H`. -/
theorem units_ii_assemble [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0)
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {K : ℝ} (hK : 0 ≤ K)
    (hAU : ∀ μ x, ζ x ≠ 0 →
      AU μ x = Ad (u x) (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x))
    (hloc : ∀ x, ∀ l l' : Site (SequenceAverages.N0 S) → Mat,
      (∀ z, (∃ w, Blocks.dinf z w ≤ 1 ∧ hW S hM hR q w ≠ 0) → l z = l' z) → AV l x = AV l' x)
    (hframe : ∀ z ∈ ptsQ hM hR (q := q), ∀ (l : Site (SequenceAverages.N0 S) → Mat),
        (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
        Transports.holderNorm S.L ((S.toDomSeq).sc y) (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)) β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV l x) ≤
          K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Λ))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z)
    {F : ℝ} (hF : ∀ x, ‖((ζ x : ℝ) : ℂ) • AU μ x‖ ≤ F) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y) U β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AU μ x) ≤
      ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y z)) * ν z) + 12 * S.L * α₁ * F := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  have hα0 := H.hα0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsupp : ∀ x, ζ x ≠ 0 → (dinf x y : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y := fun x hx => by
    by_contra hc; push_neg at hc; exact hx (hζs x hc)
  have hnear : ∀ x, (dinf x y : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y → x ∈ nearD T ΩD := fun x hx =>
    mem_nearD_of_mem (tilde_mem_cubeD hM hR hq hme heM hM3 hy hx)
  have hα32 : 32 * T.L * α₁ ≤ 1 := by
    have h64 := H.hα
    have : 32 * (T.L : ℝ) * α₁ ≤ 64 * (T.L : ℝ) ^ 2 * α₁ := by
      have hL1' : (1 : ℝ) ≤ T.L := hL1
      nlinarith [mul_nonneg hα0 (by linarith : (0 : ℝ) ≤ T.L)]
    linarith
  have hRM3 : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h8 := H.hRM8
    have hL1' : (1 : ℝ) ≤ T.L := hL1
    nlinarith
  have hi : (S.toDomSeq).sc y ≤ T.k := hscy ▸ (T.toDomSeq).sc_le y
  have hpairs : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ (S.toDomSeq).sc y →
      Transports.IsShortest x x' γ → ((ζ x' : ℝ) : ℂ) • AU μ x' ≠ 0 →
        (∀ bd ∈ γ, U.val bd = ((cfgX X).gauge u).val bd) ∧
          ∃ z, T.ef z ∈ T.Ω ((S.toDomSeq).sc y) ∧ Blocks.dinf x' z ≤ T.L ^ (S.toDomSeq).sc y := by
    intro x x' γ hne hd hγ hfx
    have hζx : ζ x' ≠ 0 := fun h0 => hfx (by rw [h0]; simp)
    have hx'y := hsupp x' hζx
    have hdR : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by exact_mod_cast hd
    have hbtw := Transports.between_of_shortest hγ
    have hp : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' → p ∈ nearD T ΩD := fun p hp => by
      have h1 : (@Blocks.d1 (SequenceAverages.N0 S) p x' : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) x x' := by
        exact_mod_cast (show Blocks.d1 p x' ≤ Blocks.d1 x x' by omega)
      have t1 : (@Blocks.dinf (SequenceAverages.N0 S) p y : ℝ) ≤
          @Blocks.dinf (SequenceAverages.N0 S) p x' + @Blocks.dinf (SequenceAverages.N0 S) x' y := by
        exact_mod_cast Blocks.dinf_triangle p x' y
      have t2 : (@Blocks.dinf (SequenceAverages.N0 S) p x' : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) p x' := by
        exact_mod_cast Blocks.dinf_le_d1 p x'
      have hdR' : (@Blocks.d1 (SequenceAverages.N0 S) x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := hdR
      exact hnear p (by linarith)
    refine ⟨fun bd hbd => val_gauge_of_near U V u (nearD T ΩD) hbond bd (hp _ (hbtw bd hbd).1)
      (hp _ (hbtw bd hbd).2), y, hscy ▸ T.ef_mem_sc y, ?_⟩
    have : (Blocks.dinf x' y : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := hx'y.le
    exact_mod_cast this
  have hcmp := Transports.holderNorm_cmp_end T H.hX hα0 hα32 hRM3 hi U u hu hβ0 hβ1
    (fun x => ((ζ x : ℝ) : ℂ) • AU μ x) hF hpairs
  refine hcmp.trans (add_le_add ?_ le_rfl)
  exact S_level_H hM hR hq hme heM u hu AU AV ζ hK H.hδ0.le hAU hloc hframe μ ν hν0 hν

set_option maxHeartbeats 25600000 in
/-- **`lem:walk-units`(ii), `ζF𝒟λ` on the given sequence**, with the transports of `𝐔`, at the scale `j(y)`. -/
theorem units_ii_FD_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (b : Bool) (κ : Fin 4) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β)
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y) U β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • FU hM hR hq hme heM U (Dd b U κ μ) x) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (QV (cubeT hM hR hq hme heM) N δ β
          (Zβ + Zi * mh1 hM hR (q := q) C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
          (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
          (16 * S.L * Csc (cubeT hM hR hq hme heM) N * (2 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
            2 * mh1 hM hR (q := q) C1 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)))) *
        (Real.exp (-(δ * S.dF y z)) * ν z) +
      12 * S.L * α₁ * (Zi * (Real.sqrt N * ∑ z ∈ ptsQ hM hR (q := q),
        (Cu1 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) ((S.toDomSeq).sc y + 2) *
          Real.exp (7 / 8 * δ * (8 * S.L + 2))) * (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z))) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set FV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := FL T V (Wf T V) ΩD h
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1 := fun μ z =>
    hW_first hM hR hC10 hC1 q z μ
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x' :=
    LipSteps.lip_of_steps h (fun z μ => (hm1 μ z).1)
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hsupp : ∀ x, ζ x ≠ 0 → (dinf x y : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y := fun x hx => by
    by_contra hc; push_neg at hc; exact hx (hζs x hc)
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  -- the constant of the frame bound
  have hQ := QV_nonneg T N (δ := δ) hβ0 hβ1 (by positivity : 0 ≤ Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) hZi
    ((S.toDomSeq).sc y)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hKK : 0 ≤ QV T N δ β (Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
      (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3) *
      (16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) +
        2 * m1 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y))) := by positivity
  refine units_ii_assemble hM hR hq hme heM hM3 U B u hu H hbond hy hβ0.le hβ1.le ζ hζs
    (FU hM hR hq hme heM U ∘ₗ DdL b U κ) (FV ∘ₗ DdL b V κ) hKK
    (fun μ' x _ => ?_) (fun x l l' hll => ?_) (fun z hz l hl Λ hΛ hlb => ?_) μ ν hν0 hν (fun x => ?_)
  · -- the gauge transformation
    show FU hM hR hq hme heM U (Dd b U κ μ') x = Ad (u x) (FV (Dd b V κ (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) x)
    rw [show FU hM hR hq hme heM U (Dd b U κ μ') =
      SFCov.AdL0 T u (FV (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b U κ μ'))) from
      FL_gauge (T := T) ΩD U V u hGp h _]
    have hm : hmul h (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b U κ μ')) =
        hmul h (Dd b V κ (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · simp only [hmul]
        congr 1
        rw [SFCov.AdL0_apply]
        exact AdInv_Dd b U V u κ z (hbond κ z (mem_nearD_of_mem (hhD z hz)))
          (hbond κ _ (mem_nearD_sub (hhD z hz) κ)) μ'
    have e2 : FV (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b U κ μ')) = FV (Dd b V κ (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) := by
      show hmul h (Gp' T.toDomSeq V (Wf T V) ΩD (hmul h (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b U κ μ')))) =
        hmul h (Gp' T.toDomSeq V (Wf T V) ΩD (hmul h (Dd b V κ (SFCov.AdL0 T (fun z => (u z)⁻¹) μ'))))
      exact congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w)) hm
    rw [e2]
    rfl
  · -- the locality
    have hm : hmul h (Dd b V κ l) = hmul h (Dd b V κ l') := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · have h0 : l z = l' z := hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩
        have h1 : l (z + sh b κ) = l' (z + sh b κ) := hll _ ⟨z, dinf_sh_le b κ z, hz⟩
        have this : Dd b V κ l z = Dd b V κ l' z := Dd_congr_at b V κ h0 h1
        simp only [hmul]
        exact congrArg (fun M => ((h z : ℝ) : ℂ) • M) this
    show FV (Dd b V κ l) x = FV (Dd b V κ l') x
    exact congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hζsT : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0 := by rw [hscy]; exact hζs
    have hζmT : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
        |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β := by rw [hscy]; exact hζm
    have hb := holder_FD H h hh1 hm1 hhl b κ hzT hΛ hlT hlb hβ0 hβ1 ζ hZβ hZi hζsT hζb hζmT
    rw [hscy] at hb
    refine hb.trans ?_
    have hphi : phiY T δ z y = δ * T.dF y z := rfl
    rw [hphi]
    have hMa : M0 T (Csc T N) z 0 (2 * Λ) ≤ 16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y)) * Λ := by
      unfold M0
      rw [hscz]
      have hp : (S.L : ℝ) ^ (2 * (S.toDomSeq).sc z) ≤ (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
      have h16 : (0 : ℝ) ≤ 16 * S.L * Csc T N := by positivity
      calc 16 * (T.L : ℝ) * Csc T N * ((T.L : ℝ) ^ (3 * (S.toDomSeq).sc z) * 0 +
            (T.L : ℝ) ^ (2 * (S.toDomSeq).sc z) * (2 * Λ))
          = 16 * (S.L : ℝ) * Csc T N * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc z) * (2 * Λ)) := by ring
        _ ≤ 16 * (S.L : ℝ) * Csc T N * (((S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y)) * (2 * Λ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) h16
        _ = _ := by ring
    have hMb : M0 T (Csc T N) z (m1 * (2 * Λ)) 0 ≤
        16 * S.L * Csc T N * (2 * m1 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)) * Λ := by
      unfold M0
      rw [hscz]
      have hp : (S.L : ℝ) ^ (3 * (S.toDomSeq).sc z) ≤ (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
      have h16 : (0 : ℝ) ≤ 16 * S.L * Csc T N := by positivity
      calc 16 * (T.L : ℝ) * Csc T N * ((T.L : ℝ) ^ (3 * (S.toDomSeq).sc z) * (m1 * (2 * Λ)) +
            (T.L : ℝ) ^ (2 * (S.toDomSeq).sc z) * 0)
          = 16 * (S.L : ℝ) * Csc T N * ((S.L : ℝ) ^ (3 * (S.toDomSeq).sc z) * (m1 * (2 * Λ))) := by ring
        _ ≤ 16 * (S.L : ℝ) * Csc T N * (((S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)) * (m1 * (2 * Λ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) h16
        _ = _ := by ring
    have hE0 : 0 ≤ Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 := by positivity
    have he0 := (Real.exp_pos (-(δ * T.dF y z))).le
    calc QV T N δ β (Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-(δ * T.dF y z)) * M0 T (Csc T N) z 0 (2 * Λ))) +
        QV T N δ β (Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 *
            (Real.exp (-(δ * T.dF y z)) * M0 T (Csc T N) z (m1 * (2 * Λ)) 0))
        ≤ QV T N δ β (Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-(δ * T.dF y z)) *
            (16 * S.L * Csc T N * (2 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y)) * Λ))) +
        QV T N δ β (Zβ + Zi * m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) Zi ((S.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-(δ * T.dF y z)) *
            (16 * S.L * Csc T N * (2 * m1 * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)) * Λ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hMa he0) hE0) hQ)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hMb he0) hE0) hQ)
      _ = _ := by ring
  · -- the sup part
    have hsum0 : 0 ≤ ∑ z ∈ ptsQ hM hR (q := q),
        (Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y + 2) * Real.exp (7 / 8 * δ * (8 * S.L + 2))) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) := by
      have hCu := Cu1_mono T N (δ := δ) hα0 hm10 (j := (S.toDomSeq).sc y + 2) le_rfl
      exact Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg hCu.1 (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (hν0 z))
    show ‖((ζ x : ℝ) : ℂ) • FU hM hR hq hme heM U (Dd b U κ μ) x‖ ≤ _
    by_cases hfx : ((ζ x : ℝ) : ℂ) • FU hM hR hq hme heM U (Dd b U κ μ) x = 0
    · rw [hfx, norm_zero]; positivity
    have hζx : ζ x ≠ 0 := fun h0 => hfx (by rw [h0]; simp)
    have hDx : FU hM hR hq hme heM U (Dd b U κ μ) x ≠ 0 := fun h0 => hfx (by rw [h0, smul_zero])
    have hhx : h x ≠ 0 := by
      intro h0
      apply hDx
      show hmul h (Gp' T.toDomSeq U (Wf T U) ΩD (hmul h (Dd b U κ μ))) x = 0
      simp only [hmul, h0, Complex.ofReal_zero, zero_smul]
    have hbx : bc S.toDomSeq x ∈ ptsQ hM hR (q := q) :=
      Finset.mem_filter.2 ⟨bc_mem_detB S x, x, rfl, x, by rw [dinf_self'' S x]; omega, hhx⟩
    have hu1 := units_i_S hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 hbx rfl μ ν hν0
      (fun z hz x' hx' => hν z hz x' hx') κ
    have hDb : hs (FU hM hR hq hme heM U (Dd b U κ μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
        Cu1 T N δ α₁ m1 ((S.toDomSeq).sc (bc S.toDomSeq x)) *
          (Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z) := by
      cases b
      · rw [Dd_false]; exact hu1.2.2.2.1
      · rw [Dd_true]; exact hu1.2.2.1
    have hdx : (dinf x y : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
      have := hsupp x hζx
      have : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by positivity
      linarith
    have hsh := sup_shift hM hR hq hM3 T hδ.le hα0 hm10 hy hbx hdx ν hν0 hDb
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |ζ x| * ‖FU hM hR hq hme heM U (Dd b U κ μ) x‖
        ≤ Zi * (Real.sqrt N * hs (FU hM hR hq hme heM U (Dd b U κ μ) x)) :=
          mul_le_mul (hζb x) (opNorm_le_sqrt_mul_hs _) (norm_nonneg _) hZi
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh (Real.sqrt_nonneg _)) hZi

end WalkLocal
end CoreLean

end
