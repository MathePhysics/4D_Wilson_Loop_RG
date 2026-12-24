/-
`lem:walk-units`(iii), the Hölder bound, on the given sequence (BALABAN_CORE.tex, `eq:unit-second-bounds`, second
line): `‖ζ𝒟F𝒟'λ‖^{(j(y))}_β` with the transports of `𝐔`, for `y ∈ ptsQ`, `ζ` supported in `Δ̃(y)`, `y' ∈ ptsQt`, and `λ`
as in `units_iii_DFD_S`.

The norm with the transports of `𝐔` is that with the transports of `id^u` up to `12Lα₁` times the supremum
(`holderNorm_cmp_end`; the supremum by `DDF_fac` at the blocks of `ptsQ` which meet `Δ̃(y)`); the latter is the norm of
`ζ𝒟F𝒟'λ'` at `V` with the trivial transports (`holderNorm_gauge_unitary`, the gauge transformation at the sites where
`ζ ≠ 0`), bounded by `holder_DFD` at the scale `j(y)`.

* `HDFDc`: the constant of `holder_DFD` without its exponential;
* `units_iii_HDFD_S`.
-/
module

public import CoreLean.WalkSecFac

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The constant of `holder_DFD` without its exponential, at the scales `j = j(y)`, `j' = j(y')`, and `k`. -/
def HDFDc (T : SeqDom) (N : ℕ) (δ α₁ β m1 Zβ Zi : ℝ) (j j' kk : ℕ) (Λ Λm : ℝ) : ℝ :=
  ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ j) ^ β *
      ((Zβ + Zi * m1 * (T.L : ℝ) ^ j + Zi) *
        (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
          (((T.L : ℝ) ^ j)⁻¹ ^ 2 * (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * (j' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
            (Lw T α₁ Λ (Λm + m1 * (T.L : ℝ) ^ j' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β))) +
    ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ j) ^ β *
      ((Zβ + Zi * m1 * (T.L : ℝ) ^ j + Zi) *
        (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ j)⁻¹ ^ 2 *
          (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * (j' + 1)))))) *
      Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
        (m1 * (2 * Λ)) +
    ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ j) ^ β *
      ((Zβ * m1 + 2 * Zi * m1 * (T.L : ℝ) ^ j + Zi * m1) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ j)⁻¹ *
          (16 * T.L * Csc T N * (T.L : ℝ) ^ (2 * (j' + 1))))) *
      Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
        (2 * Λ) +
    ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ j) ^ β *
      ((Zβ * m1 + 2 * Zi * m1 * (T.L : ℝ) ^ j + Zi * m1) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ j)⁻¹ *
          (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * (j' + 1))))) *
      Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
        (m1 * (2 * Λ))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 25600000 in
/-- **`lem:walk-units`(iii), `‖ζ𝒟F𝒟'λ‖^{(j(y))}_β` on the given sequence**, with the transports of `𝐔`. -/
theorem units_iii_HDFD_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q))
    {lam : Site (SequenceAverages.N0 S) → Mat} {F Hl β : ℝ} (hF : 0 ≤ F) (hHl0 : 0 ≤ Hl) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam x' = 0)
    (hbd : ∀ x', ‖lam x'‖ ≤ F)
    (hHl : Transports.holderNorm S.L ((S.toDomSeq).sc y') U β (fun (_ : Unit) => lam) ≤ Hl)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y) U β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x) ≤
      HDFDc (cubeT hM hR hq hme heM) N δ α₁ β (mh1 hM hR (q := q) C1) Zβ Zi ((S.toDomSeq).sc y)
          ((S.toDomSeq).sc y') ((S.toDomSeq).sc y) F (Hl + 12 * (cubeT hM hR hq hme heM).L * α₁ * F) *
        Real.exp (-(δ * S.dF y y')) +
      12 * (cubeT hM hR hq hme heM).L * α₁ * (Zi * (Real.sqrt N *
        (KDu (cubeT hM hR hq hme heM) S N δ α₁ β C1 * (F + Hl) * Real.exp (7 / 8 * δ * (8 * S.L + 2)) *
          Real.exp (-(7 / 8 * δ * S.dF y y'))))) := by
  classical
  set T := cubeT hM hR hq hme heM with hT
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1 := fun μ z =>
    hW_first hM hR hC10 hC1 q z μ
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  obtain ⟨hyT', hscy'⟩ := ptsQt_T hM hR hq hme heM hM3 hy'
  have hβ1' : β < 1 := by linarith
  have hsupζ : ∀ x, ζ x ≠ 0 → (Blocks.dinf x y : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y := fun x hx => by
    by_contra hc; push_neg at hc; exact hx (hζs x hc)
  have hmemD : ∀ x, (Blocks.dinf x y : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y → x ∈ ΩD := fun x hx =>
    tilde_mem_cubeD hM hR hq hme heM hM3 hy hx
  have hnearD : ∀ x, (Blocks.dinf x y : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y → x ∈ nearD T ΩD := fun x hx =>
    mem_nearD_of_mem (hmemD x hx)
  have hay : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := one_le_pow₀ hL1
  -- the numbers of the transports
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
  -- the supremum
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    push_cast
    nlinarith
  have hKDu0 : 0 ≤ KDu T S N δ α₁ β C1 := by
    have hcn := consts_nonneg (N := N) H
    have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β :=
      C2nd_nonneg T hδ.le (by unfold Csc; positivity) (by positivity) hα0 hβ0 hβ1' 1
    have hNW : 0 ≤ NW T := by unfold NW; positivity
    have hK11 : 0 ≤ KDV1 T N δ α₁ β 1 1 := by unfold KDV1 Lw; positivity
    have hNS := NSf_nonneg T δ
    have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    have hL0 : (0 : ℝ) < S.L := by linarith
    have : 0 ≤ Csc T N := by unfold Csc; positivity
    unfold KDu Km1; have := hcn.1; have := hcn.2; positivity
  set Fo := Zi * (Real.sqrt N * (KDu T S N δ α₁ β C1 * (F + Hl) * Real.exp (7 / 8 * δ * (8 * S.L + 2)) *
    Real.exp (-(7 / 8 * δ * S.dF y y')))) with hFo
  have hFo0 : 0 ≤ Fo := by positivity
  have hF' : ∀ x, ‖((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x‖ ≤ Fo := by
    intro x
    by_cases hfx : ((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x = 0
    · rw [hfx, norm_zero]; exact hFo0
    have hζx : ζ x ≠ 0 := fun h0 => hfx (by rw [h0]; simp)
    have hDx : Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x ≠ 0 := fun h0 => hfx (by rw [h0, smul_zero])
    -- the block of `x` is one of `ptsQ`
    have hbx : bc S.toDomSeq x ∈ ptsQ hM hR (q := q) := by
      have hw : ∃ w, Blocks.dinf w x ≤ 1 ∧ h w ≠ 0 := by
        by_contra hc
        push_neg at hc
        apply hDx
        have hz1 : FU hM hR hq hme heM U (Dd b' U ν lam) x = 0 := by
          show hmul h (Gp' T.toDomSeq U (Wf T U) ΩD (hmul h (Dd b' U ν lam))) x = 0
          simp only [hmul, hc x (by rw [dinf_self'' S x]; omega), Complex.ofReal_zero, zero_smul]
        have hz2 : FU hM hR hq hme heM U (Dd b' U ν lam) (x + sh b κ) = 0 := by
          show hmul h (Gp' T.toDomSeq U (Wf T U) ΩD (hmul h (Dd b' U ν lam))) (x + sh b κ) = 0
          simp only [hmul, hc (x + sh b κ) (dinf_sh_le b κ x), Complex.ofReal_zero, zero_smul]
        have := Dd_congr_at b U κ (l := FU hM hR hq hme heM U (Dd b' U ν lam)) (l' := 0) (w := x)
          (by rw [hz1]; rfl) (by rw [hz2]; rfl)
        rw [this]
        cases b
        · rw [Dd_false]; simp [Dbw, Ad]
        · rw [Dd_true]; simp [Dfw, Ad]
      obtain ⟨w, hw1, hw2⟩ := hw
      exact Finset.mem_filter.2 ⟨bc_mem_detB S x, x, rfl, w, hw1, hw2⟩
    have hDb := DDF_fac hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hbx rfl hy' hF hHl0 hβ0 hβ1 hsupp hbd hHl
      b κ b' ν
    have hdx : (Blocks.dinf x y : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by linarith [hsupζ x hζx]
    have hdF : S.dF y y' ≤ (8 * S.L + 2) + S.dF (bc S.toDomSeq x) y' := by
      have t1 := S.dF_triangle y x y'
      have t2 := S.dF_triangle x (bc S.toDomSeq x) y'
      have t3 := dF_cube_le (S := S) hRMS hdx
      have t4 := dF_bc_le (S := S) x
      linarith
    have he : Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) y')) ≤
        Real.exp (7 / 8 * δ * (8 * S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hdF (by positivity : (0 : ℝ) ≤ 7 / 8 * δ)
      linarith
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hFo]
    have hK0 : 0 ≤ KDu T S N δ α₁ β C1 * (F + Hl) := mul_nonneg hKDu0 (by positivity)
    calc |ζ x| * ‖Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x‖
        ≤ Zi * (Real.sqrt N * hs (Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x)) :=
          mul_le_mul (hζb x) (opNorm_le_sqrt_mul_hs _) (norm_nonneg _) hZi
      _ ≤ Zi * (Real.sqrt N * (KDu T S N δ α₁ β C1 * (F + Hl) *
            (Real.exp (7 / 8 * δ * (8 * S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y y'))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDb.trans ?_) (Real.sqrt_nonneg _)) hZi
          exact mul_le_mul_of_nonneg_left he hK0
      _ = _ := by ring
  -- the pairs which enter
  have hpairs : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ (S.toDomSeq).sc y →
      Transports.IsShortest x x' γ →
      ((ζ x' : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x' ≠ 0 →
        (∀ bd ∈ γ, U.val bd = ((cfgX X).gauge u).val bd) ∧
          ∃ z, T.ef z ∈ T.Ω ((S.toDomSeq).sc y) ∧ Blocks.dinf x' z ≤ T.L ^ (S.toDomSeq).sc y := by
    intro x x' γ hne hd hγ hfx
    have hζx : ζ x' ≠ 0 := fun h0 => hfx (by rw [h0]; simp)
    have hx'y := hsupζ x' hζx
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
      exact hnearD p (by linarith)
    refine ⟨fun bd hbd => val_gauge_of_near U V u (nearD T ΩD) hbond bd (hp _ (hbtw bd hbd).1)
      (hp _ (hbtw bd hbd).2), y, hscy ▸ T.ef_mem_sc y, ?_⟩
    have : (Blocks.dinf x' y : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := hx'y.le
    exact_mod_cast this
  have hcmp := Transports.holderNorm_cmp_end T H.hX hα0 hα32 hRM3 hi U u hu hβ0.le (by linarith)
    (fun x => ((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x) hF' hpairs
  refine hcmp.trans (add_le_add ?_ le_rfl)
  -- the gauge transformation at the sites where `ζ ≠ 0`
  set lam' := SFCov.AdL0 T (fun z => (u z)⁻¹) lam with hlam'
  set AV : Site (SequenceAverages.N0 S) → Mat := Dd b V κ (FL T V (Wf T V) ΩD h (Dd b' V ν lam')) with hAV
  have hF1 := FL_gauge (T := T) ΩD U V u hGp h (Dd b' U ν lam)
  have e1 : hmul h (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b' U ν lam)) = hmul h (Dd b' V ν lam') :=
    (hmul_AdL0 (S := T) (fun z => (u z)⁻¹) h (Dd b' U ν lam)).trans (hmulDd_gauge ΩD U V u hbond h hhD b' ν lam)
  have hF2 : FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun z => (u z)⁻¹) (Dd b' U ν lam)) =
      FL T V (Wf T V) ΩD h (Dd b' V ν lam') :=
    congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w)) e1
  have hFU : FU hM hR hq hme heM U (Dd b' U ν lam) = SFCov.AdL0 T u (FL T V (Wf T V) ΩD h (Dd b' V ν lam')) :=
    hF1.trans (congrArg (SFCov.AdL0 T u) hF2)
  have hfun : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x) =
      (fun (_ : Unit) x => Ad (u x) (((ζ x : ℝ) : ℂ) • AV x)) := by
    funext _ x
    by_cases hz : ζ x = 0
    · simp [hz, Ad]
    have hx1 := hsupζ x hz
    have hxN : x ∈ nearD T ΩD := hnearD x (by linarith)
    have hx1N : (x - unit (SequenceAverages.N0 S) κ : Site (SequenceAverages.N0 S)) ∈ nearD T ΩD := by
      have t1 : (Blocks.dinf (x - unit (SequenceAverages.N0 S) κ) y : ℝ) ≤
          Blocks.dinf (x - unit (SequenceAverages.N0 S) κ) x + Blocks.dinf x y := by
        exact_mod_cast Blocks.dinf_triangle _ x y
      have t2 : (Blocks.dinf (x - unit (SequenceAverages.N0 S) κ) x : ℝ) ≤ 1 := by exact_mod_cast dinf_sub_unit x κ
      exact hnearD _ (by linarith)
    rw [Ad_smul]
    congr 1
    rw [hFU]
    exact Dd_gauge_at b U V u κ x (hbond κ x hxN) (hbond κ _ hx1N) _
  have hgu := (congrArg (fun f => Transports.holderNorm T.L ((S.toDomSeq).sc y)
      ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β f) hfun).trans
    (SFBounds.holderNorm_gauge_unitary T.L ((S.toDomSeq).sc y) SmallPlaquettes.triv u hu β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV x))
  refine (le_of_eq hgu).trans ?_
  -- the argument in the frame
  have hAd0 : ∀ (W' : GLN), Ad W' (0 : Mat) = 0 := fun W' => by simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hsuppT : ∀ x', (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam' x' = 0 := fun x' hx' => by
    rw [hscy'] at hx'
    show Ad (u x')⁻¹ (lam x') = 0
    rw [hsupp x' hx', hAd0]
  have hbdT : ∀ x', hs (lam' x') ≤ F := fun x' => by
    show hs (Ad (u x')⁻¹ (lam x')) ≤ F
    have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (lam x'))
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    rw [← e]
    exact (hs_le_opNorm hN _).trans (hbd x')
  have hi' : (S.toDomSeq).sc y' ≤ T.k := hscy' ▸ (T.toDomSeq).sc_le y'
  have hsupp' : ∀ x', lam x' ≠ 0 → (Blocks.dinf x' y' : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y' := fun x' hx => by
    by_contra hc; push_neg at hc; exact hx (hsupp x' hc)
  have hnear' : ∀ p, (Blocks.dinf p y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y' → p ∈ nearD T ΩD := fun p hp =>
    mem_nearD_of_mem (ptsQt_cubeD hM hR hq hme heM hM3 hy' hp)
  have hpairs' : ∀ x0 x1 (γ : List (Bond (SequenceAverages.N0 T))), x0 ≠ x1 →
      Blocks.d1 x0 x1 ≤ T.L ^ (S.toDomSeq).sc y' → Transports.IsShortest x0 x1 γ → lam x1 ≠ 0 →
        (∀ bd ∈ γ, U.val bd = ((cfgX X).gauge u).val bd) ∧
          ∃ z, T.ef z ∈ T.Ω ((S.toDomSeq).sc y') ∧ Blocks.dinf x1 z ≤ T.L ^ (S.toDomSeq).sc y' := by
    intro x0 x1 γ hne hd hγ hfx
    have hx'y := hsupp' x1 hfx
    have hdR : (Blocks.d1 x0 x1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := by exact_mod_cast hd
    have hbtw := Transports.between_of_shortest hγ
    have hp : ∀ p, Blocks.d1 x0 p + Blocks.d1 p x1 = Blocks.d1 x0 x1 → p ∈ nearD T ΩD := fun p hp => by
      have h1 : (@Blocks.d1 (SequenceAverages.N0 S) p x1 : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) x0 x1 := by
        exact_mod_cast (show Blocks.d1 p x1 ≤ Blocks.d1 x0 x1 by omega)
      have t1 : (@Blocks.dinf (SequenceAverages.N0 S) p y' : ℝ) ≤
          @Blocks.dinf (SequenceAverages.N0 S) p x1 + @Blocks.dinf (SequenceAverages.N0 S) x1 y' := by
        exact_mod_cast Blocks.dinf_triangle p x1 y'
      have t2 : (@Blocks.dinf (SequenceAverages.N0 S) p x1 : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) p x1 := by
        exact_mod_cast Blocks.dinf_le_d1 p x1
      have hdR' : (@Blocks.d1 (SequenceAverages.N0 S) x0 x1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := hdR
      exact hnear' p (by linarith)
    refine ⟨fun bd hbd => val_gauge_of_near U V u (nearD T ΩD) hbond bd (hp _ (hbtw bd hbd).1)
      (hp _ (hbtw bd hbd).2), y', hscy' ▸ T.ef_mem_sc y', ?_⟩
    have : (Blocks.dinf x1 y' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := hx'y.le
    exact_mod_cast this
  have hcmp' := Transports.holderNorm_cmp_end2 T H.hX hα0 hα32 hRM3 hi' U u hu hβ0.le (by linarith) lam hbd hpairs'
  have hH2 : Transports.holderNorm T.L ((S.toDomSeq).sc y')
      ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β (fun (_ : Unit) => lam) ≤
      Hl + 12 * T.L * α₁ * F := hcmp'.trans (add_le_add hHl le_rfl)
  have hmodT : ∀ (a c : Site (SequenceAverages.N0 T)), (Blocks.d1 a c : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y' →
      hs (lam' a - lam' c) ≤ (Hl + 12 * T.L * α₁ * F) * ((Blocks.d1 a c : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β :=
    fun a c hac => by
      rw [hscy'] at hac ⊢
      have hac' : Blocks.d1 a c ≤ T.L ^ (S.toDomSeq).sc y' := by exact_mod_cast hac
      exact Transports.mod_of_holder hN u hu lam hH2 a c hac'
  -- the frame bound
  have hΛm : 0 ≤ Hl + 12 * T.L * α₁ * F := by positivity
  have hζsT : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0 := by rw [hscy]; exact hζs
  have hζmT : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β := by rw [hscy]; exact hζm
  have hfr := holder_DFD H h hh1 hm1 hyT' hF hΛm hβ0 hβ1 hsuppT hbdT hmodT ζ hZβ hZi hζsT hζb hζmT
    (kk := (T.toDomSeq).sc y) le_rfl b κ b' ν
  rw [hscy, hscy'] at hfr
  have hfr' : Transports.holderNorm S.L ((S.toDomSeq).sc y) SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV x) ≤
      HDFDc T N δ α₁ β m1 Zβ Zi ((S.toDomSeq).sc y) ((S.toDomSeq).sc y') ((S.toDomSeq).sc y) F
        (Hl + 12 * T.L * α₁ * F) * Real.exp (-(δ * T.dF y y')) := by
    refine hfr.trans (le_of_eq ?_)
    unfold HDFDc
    ring
  refine hfr'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (nonneg_of_le_mul_exp Transports.holderNorm_nonneg hfr' (Real.exp_pos _)))
  exact neg_le_neg (mul_le_mul_of_nonneg_left (dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y y')
    hδ.le)

end WalkLocal
end CoreLean

end
