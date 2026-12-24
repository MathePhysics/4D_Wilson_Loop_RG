/-
The Hölder bound of `lem:walk-units`(iii) for `ζ𝒟F𝒟'λ` in the frame, with the scaling of the core (BALABAN_CORE.tex,
`eq:unit-second-bounds`, second line), at the scale `j = j(y)`:
`ζ𝒟F𝒟'λ = ζ₁𝒟v₁ - ζ₁𝒟v₂ + ζ(∂_𝒟h)(v₁ - v₂)`; the first two terms as in `holder_DFD`, the third by `eq:unit-holder`
(`holder_vi_triv`) applied to `f = (∂_𝒟h)v`, `v = v₁ - v₂`, whose size and steps on the cube of the radius `2a_j`
about `y` are bounded by the suprema of `v` and `D_μv` there (`near_Dstar`, `near_vals`, `sec_v1`, `near_grad` at
the blocks of the cube, `L^{j(z)} ≤ La_j`, `d(y, y(z)) ≤ 8L + 2`), the mixed second differences `m₂` of `h`, and the
field on the bonds of the cube (`normX_cube`, `step_v`).

* `ball_facts`: the blocks of the points of the cube;
* `holder_DFD2`.
-/
module

public import CoreLean.WalkUnitsSec5
public import CoreLean.WalkGpTKerD

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

/-- **The blocks of the points of the cube of the radius `2a_j` about `y`**: their scales are at most `j + 1`, and
their centres are at the weighted distance at most `8L + 2` from `y`. -/
lemma ball_facts {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y z : Site (SequenceAverages.N0 T)}
    (hz : (dinf z y : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) :
    (T.L : ℝ) ^ (T.toDomSeq).sc (bc T.toDomSeq z) ≤ T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y ∧
      T.dF y (bc T.toDomSeq z) ≤ 8 * T.L + 2 := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hRM2 : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by have := H.hRM8; nlinarith
  have hns := (near_scale_two T H.hRM8 (y' := y) (z := z) hz.le).2
  refine ⟨?_, ?_⟩
  · rw [sc_bc, ← pow_succ']
    exact pow_le_pow_right₀ hL1 hns
  · have h1 := dF_cube_le (S := T) hRM2 hz
    have h2 := dF_bc_le (S := T) z
    have := T.dF_triangle y z (bc T.toDomSeq z)
    linarith

/-- **`lem:walk-units`(iii), `‖ζ𝒟F𝒟'λ‖^{(j)}_β`** with the scaling of the core, in the frame, at `j = j(y)`. -/
theorem holder_DFD2_on {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm20 : 0 ≤ m2)
    (hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 T)),
      z ∈ ΩD → |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β)
    (hβ1' : β < 1)
    (hsupp : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ)
    (hmod : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam a - lam b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h (Dd b' (cfgX X) ν lam)) x) ≤
      ((T.L : ℝ) ^ (T.toDomSeq).sc y / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
            (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
              (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
                (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
                (Lw T α₁ Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β))) *
          Real.exp (-(δ * T.dF y y')) +
        ((T.L : ℝ) ^ (T.toDomSeq).sc y / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
            (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
              (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)))))) *
          Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
            Real.exp (-(δ * T.dF y y')) * (m1 * (2 * Λ)) +
        (Zi + Zβ) * (Real.sqrt N * (m1 *
            ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ * (2 * Λ) +
              Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ 2 * NSf T δ *
                (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y')))) +
          (T.L : ℝ) ^ (T.toDomSeq).sc y * (m1 *
            ((KDV1 T N δ α₁ (min β (1 / 2)) Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) +
                2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
                  (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ * (m1 * (2 * Λ))) *
                (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y'))) +
              6 * (α₁ * T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) *
                ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ *
                    (2 * Λ) +
                  Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ 2 * NSf T δ *
                    (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) *
                    Real.exp (-(7 / 8 * δ * T.dF y y'))))) +
            m2 * ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ *
                (2 * Λ) +
              Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ 2 * NSf T δ *
                (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) *
                Real.exp (-(7 / 8 * δ * T.dF y y'))))))) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  let βp := min β (1 / 2)
  have hβp₀ : 0 < βp := lt_min hβ0 (by norm_num)
  have hβp₁ : βp ≤ 1 / 2 := min_le_right _ _
  have hδ := H.hδ0
  have hα0 := H.hα0
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y with haj_def
  have haj : 0 < aj := by positivity
  set U := cfgX X
  set s : Site (SequenceAverages.N0 T) := sh b κ
  have hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x' := LipSteps.lip_of_steps h (fun z μ => (hm1 μ z).1)
  set f1 := hmul h lam with hf1
  set mu := hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' U ν lam) with hmu
  have e1 : hmul h (Dd b' U ν lam) = Dd b' U ν f1 - mu := hmul_Dd b' U ν h lam
  set V1 := Gp' T.toDomSeq U W ΩD (Dd b' U ν f1)
  set V2 := Gp' T.toDomSeq U W ΩD mu
  have hFL : FL T U W ΩD h (Dd b' U ν lam) = hmul h (V1 - V2) := by
    rw [FL_apply, e1, map_sub]
  set ζ1 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * h (x + s)
  set ζ1n : Site (SequenceAverages.N0 T) → ℝ := fun x => -(ζ x * h (x + s))
  set fv : Site (SequenceAverages.N0 T) → Mat := fun x => (((h (x + s) - h x : ℝ)) : ℂ) • (V1 x - V2 x)
  have hsplit : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b U κ (FL T U W ΩD h (Dd b' U ν lam)) x) =
      (fun (_ : Unit) x => (((ζ1 x : ℝ) : ℂ) • Dd b U κ V1 x + ((ζ1n x : ℝ) : ℂ) • Dd b U κ V2 x) +
        ((ζ x : ℝ) : ℂ) • fv x) := by
    funext _ x
    rw [hFL, Dd_hmul, Dd_sub]
    simp only [Pi.sub_apply, ζ1, ζ1n, fv]
    push_cast
    module
  rw [hsplit]
  -- the cut-offs
  have hζ1s : ∀ x, aj ≤ (dinf x y : ℝ) → ζ1 x = 0 := fun x hx => by simp only [ζ1, hζs x hx, zero_mul]
  have hζ1ns : ∀ x, aj ≤ (dinf x y : ℝ) → ζ1n x = 0 := fun x hx => by
    simp only [ζ1n, hζs x hx, zero_mul, neg_zero]
  have hζ1b : ∀ x, |ζ1 x| ≤ Zi := fun x => by
    simp only [ζ1]; rw [abs_mul]
    nlinarith only [hζb x, hh1 (x + s), abs_nonneg (ζ x), abs_nonneg (h (x + s))]
  have hζ1nb : ∀ x, |ζ1n x| ≤ Zi := fun x => by simp only [ζ1n]; rw [abs_neg]; exact hζ1b x
  have hζ1m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1 x - ζ1 x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd =>
    cut1_mod ζ h hh1 hm10 hZi haj hβ0 hβ1'.le hhl hζb hζm s x x' hd
  have hζ1nm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1n x - ζ1n x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    have e : ζ1n x - ζ1n x' = -(ζ1 x - ζ1 x') := by simp only [ζ1n, ζ1]; ring
    rw [e, abs_neg]; exact hζ1m x x' hd
  -- the sources
  have hf1s : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f1 x' = 0 := fun x' hx' => by
    simp only [f1, hmul, hsupp x' hx', smul_zero]
  have hf1b : ∀ x', hs (f1 x') ≤ Λ := fun x' => (hs_hmul_le h hh1 lam x').trans (hbd x')
  have hf1m := hmul_mod_le_one h hh1 hm1 hβ0 hβ1'.le hbd hmod
  obtain ⟨hmus, hmub⟩ := mu_bounds H h hm1 b' ν hsupp hbd
  have hΛ' : 0 ≤ Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ := by positivity
  have hm2' : 0 ≤ m1 * (2 * Λ) := by positivity
  have hZ1 : 0 ≤ Zβ + Zi * m1 * aj := by positivity
  have bA := hol_sec_v1 H hy' hΛ hΛ' hβ0 hβ1' hf1s hf1b hf1m ζ1 hZ1 hZi hζ1s hζ1b hζ1m (le_refl _) b κ b' ν
  have bB := hol_near_grad H hy' hβ0 hβ1' ζ1n hZ1 hZi hζ1ns hζ1nb hζ1nm (le_refl _) b κ hm2' hmus hmub
  refine (holderNorm_add_le' _ _).trans (add_le_add ((holderNorm_add_le' _ _).trans (add_le_add bA bB)) ?_)
  -- the suprema of `v` and `D_μv` on the cube of the radius `2a_j`
  have hcn := consts_nonneg (N := N) H
  have hNS := NSf_nonneg T δ
  have hE8 := Real.exp_pos (7 / 8 * δ * (8 * T.L + 2))
  set Ed := Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y')) with hEd
  have hEd0 : 0 ≤ Ed := by positivity
  have hshift : ∀ z, (dinf z y : ℝ) < 2 * aj →
      Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z) y')) ≤ Ed := fun z hz => by
    have hb := (ball_facts H hz).2
    rw [hEd, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := T.dF_triangle y (bc T.toDomSeq z) y'
    have hδ0 := H.hδ0
    nlinarith only [this, hb, hδ0]
  set Sv := (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * aj) * NSf T δ * (2 * Λ) +
    Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * aj) ^ 2 * NSf T δ * (m1 * (2 * Λ))) * Ed with hSv
  set Sdv := (KDV1 T N δ α₁ βp Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) +
    2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
      (T.L * aj) * NSf T δ * (m1 * (2 * Λ))) * Ed with hSdv
  have hsv : ∀ z, (dinf z y : ℝ) < 2 * aj → hs (V1 z - V2 z) ≤ Sv := fun z hz => by
    obtain ⟨hp, -⟩ := ball_facts H hz
    have hyz := SFBounds.bc_mem_detB T z
    have hxz := SFBounds.mem_blk_bc T z
    have c1 := near_Dstar H hyz hy' hxz hΛ hf1s hf1b b' ν
    have c2 := near_vals H hyz hy' hxz hm2' hmus hmub
    have hp2 : (T.L : ℝ) ^ (2 * (T.toDomSeq).sc (bc T.toDomSeq z)) ≤ (T.L * aj) ^ 2 := by
      rw [pow_mul']; exact pow_le_pow_left₀ (by positivity) hp 2
    have hE := hshift z hz
    refine (RegularAverages.hs_sub_le' _ _).trans ?_
    have hC1 : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * NSf T δ * (2 * Λ) := by
      have := hcn.1; positivity
    have hC2 : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * NSf T δ * (m1 * (2 * Λ)) := by
      have := hcn.1; positivity
    have u1 : Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (T.toDomSeq).sc (bc T.toDomSeq z) * NSf T δ *
        Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z) y')) * (2 * Λ) ≤
        Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * aj) * NSf T δ * (2 * Λ) * Ed := by
      have := mul_le_mul hp hE (Real.exp_pos _).le (by positivity)
      have k := mul_le_mul_of_nonneg_left this hC1
      linarith only [k]
    have u2 : Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc (bc T.toDomSeq z)) *
        NSf T δ * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z) y')) * (m1 * (2 * Λ)) ≤
        Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * aj) ^ 2 * NSf T δ * (m1 * (2 * Λ)) * Ed := by
      have := mul_le_mul hp2 hE (Real.exp_pos _).le (by positivity)
      have k := mul_le_mul_of_nonneg_left this hC2
      linarith only [k]
    rw [hSv]
    linarith only [c1, c2, u1, u2]
  have hsdv : ∀ z (μ : Fin 4), (dinf z y : ℝ) < 2 * aj → hs (Dfw 1 U μ (fun x => V1 x - V2 x) z) ≤ Sdv := by
    intro z μ hz
    obtain ⟨hp, -⟩ := ball_facts H hz
    have hyz := SFBounds.bc_mem_detB T z
    have hxz := SFBounds.mem_blk_bc T z
    have hmodp (x x' : Site (SequenceAverages.N0 T)) (hd : (d1 x x' : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y') :
        hs (hmul h lam x - hmul h lam x') ≤
          (Λm + m1 * (T.L : ℝ) ^ T.toDomSeq.sc y' * Λ) *
            ((d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ βp := by
      refine (hf1m x x' hd).trans (mul_le_mul_of_nonneg_left ?_ hΛ')
      exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) ((div_le_one (by positivity)).2 hd)
        hβp₀.le (min_le_left _ _)
    have c1 := sec_v1 H hyz hy' hxz hΛ hΛ' hβp₀ hβp₁ hf1s hf1b hmodp true μ b' ν
    have c2 := near_grad H hyz hy' hxz hm2' hmus hmub true μ
    have hE := hshift z hz
    have e : Dfw 1 U μ (fun x => V1 x - V2 x) z = Dd true U μ V1 z - Dd true U μ V2 z := by
      rw [Dd_true, Dd_true]; simp only [Dfw, Ad_sub, inv_one, one_smul]; abel
    rw [e]
    refine (RegularAverages.hs_sub_le' _ _).trans ?_
    have hK0 : 0 ≤ KDV1 T N δ α₁ βp Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) := by
      have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ βp :=
        C2nd_nonneg T hδ.le (by unfold Csc; positivity) (by positivity) hα0 hβp₀ (hβp₁.trans_lt (by norm_num)) 1
      have hNW : 0 ≤ NW T := by unfold NW; positivity
      unfold KDV1 Lw; positivity
    have hC2 : 0 ≤ 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
        NSf T δ * (m1 * (2 * Λ)) := by have := hcn.2; positivity
    have u1 := mul_le_mul_of_nonneg_left hE hK0
    have u2 : 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
        (T.L : ℝ) ^ (T.toDomSeq).sc (bc T.toDomSeq z) * NSf T δ * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z) y')) *
          (m1 * (2 * Λ)) ≤
        2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
          (T.L * aj) * NSf T δ * (m1 * (2 * Λ)) * Ed := by
      have := mul_le_mul hp hE (Real.exp_pos _).le (by positivity)
      have k := mul_le_mul_of_nonneg_left this hC2
      linarith only [k]
    rw [hSdv]
    linarith only [c1, c2, u1, u2]
  have hSv0 : 0 ≤ Sv := (hs_nonneg _).trans (hsv y (by rw [dinf_self'' T y]; push_cast; positivity))
  have hSdv0 : 0 ≤ Sdv := (hs_nonneg _).trans (hsdv y 0 (by rw [dinf_self'' T y]; push_cast; positivity))
  set t := Real.sqrt N * (m1 * Sv + aj * (m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv)) with ht
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := by positivity
  have hft : ∀ z, (dinf z y : ℝ) < 2 * aj → ‖fv z‖ ≤ t := fun z hz => by
    refine (opNorm_le_sqrt_mul_hs _).trans ?_
    simp only [fv]
    rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |h (z + s) - h z| * hs (V1 z - V2 z) ≤ m1 * Sv :=
      mul_le_mul (hm1_sh h hm1 b κ z) (hsv z hz) (hs_nonneg _) hm10
    have h2 : 0 ≤ aj * (m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv) := by positivity
    calc Real.sqrt N * (|h (z + s) - h z| * hs (V1 z - V2 z)) ≤ Real.sqrt N * (m1 * Sv) :=
          mul_le_mul_of_nonneg_left h1 hN0
      _ ≤ t := mul_le_mul_of_nonneg_left (by linarith) hN0
  have hstep : ∀ (μ : Fin 4) (p : Site (SequenceAverages.N0 T)), (dinf p y : ℝ) < 2 * aj →
      (dinf (p + unit _ μ) y : ℝ) < 2 * aj →
      hs (fv (p + unit _ μ) - fv p) ≤ m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv := by
    intro μ p hp hp'
    set v : Site (SequenceAverages.N0 T) → Mat := fun x => V1 x - V2 x with hv
    have e : fv (p + unit _ μ) - fv p = (((h (p + unit _ μ + s) - h (p + unit _ μ) : ℝ)) : ℂ) •
        (v (p + unit _ μ) - v p) + (((h (p + unit _ μ + s) - h (p + unit _ μ) - (h (p + s) - h p) : ℝ)) : ℂ) • v p := by
      simp only [fv, hv]; push_cast; module
    rw [e]
    refine (hs_add_le _ _).trans ?_
    rw [RegularAverages.hs_smul, RegularAverages.hs_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hd1 : |h (p + unit _ μ + s) - h (p + unit _ μ)| ≤ m1 := hm1_sh h hm1 b κ _
    have hd2 : |h (p + unit _ μ + s) - h (p + unit _ μ) - (h (p + s) - h p)| * hs (v p) ≤
        m2 * Sv := by
      by_cases hpD : p ∈ ΩD
      · have hd := hm2 true μ b κ p hpD
        have e₁ : p + sh (n := SequenceAverages.N0 T) true μ = p + unit _ μ := by simp [sh]
        rw [e₁] at hd
        have e₂ : h (p + unit _ μ + s) - h (p + unit _ μ) - (h (p + s) - h p) =
            h (p + unit _ μ + s) - h (p + unit _ μ) - h (p + s) + h p := by ring
        rw [e₂]
        exact mul_le_mul hd (hsv p hp) (hs_nonneg _) hm20
      · have h₁ : V1 p = 0 := Gp'_out _ _ _ _ _ hpD
        have h₂ : V2 p = 0 := Gp'_out _ _ _ _ _ hpD
        have hvp : v p = 0 := by simp [hv, h₁, h₂]
        rw [hvp, CoreLean.SupportCont.hs_zero, mul_zero]
        exact mul_nonneg hm20 hSv0
    have hX := normX_cube H μ hp hp'
    have hsvp := step_v H v μ p
    have hv1 := hsv _ hp'
    have hv0 := hsv p hp
    have hdv := hsdv p μ hp
    have hsteps : hs (v (p + unit _ μ) - v p) ≤ Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv := by
      refine hsvp.trans (add_le_add hdv ?_)
      have : ‖X μ p‖ * hs (v (p + unit _ μ)) ≤ α₁ * T.L * aj⁻¹ * Sv :=
        mul_le_mul hX hv1 (hs_nonneg _) (by positivity)
      linarith only [this]
    exact add_le_add (mul_le_mul hd1 hsteps (hs_nonneg _) hm10) hd2
  have hfd : ∀ bd : Bond (SequenceAverages.N0 T), (dinf bd.site y : ℝ) < 2 * aj → (dinf bd.plus y : ℝ) < 2 * aj →
      ‖fv bd.plus - fv bd.site‖ ≤ t / aj := by
    intro bd h1 h2
    have hs1 : hs (fv bd.plus - fv bd.site) ≤ m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv := by
      unfold Bond.plus at h2 ⊢
      split_ifs at h2 ⊢ with hpos
      · exact hstep bd.dir bd.site h1 h2
      · have h1' : (dinf (bd.site - unit _ bd.dir + unit _ bd.dir) y : ℝ) < 2 * aj := by rwa [sub_add_cancel]
        have := hstep bd.dir (bd.site - unit _ bd.dir) h2 h1'
        rw [sub_add_cancel] at this
        have e : fv (bd.site - unit _ bd.dir) - fv bd.site = -(fv bd.site - fv (bd.site - unit _ bd.dir)) := by abel
        rw [e, SupportCont.hs_neg]
        exact this
    refine (opNorm_le_sqrt_mul_hs _).trans ?_
    have : t / aj = Real.sqrt N * (m1 * Sv / aj + (m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv)) := by
      rw [ht]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hN0
    have : 0 ≤ m1 * Sv / aj := by positivity
    linarith
  exact holder_vi_triv T.Lpos hβ0 hβ1'.le y ζ fv hZi hZβ ht0 hζs hζb hζm hft hfd

/-- The frame estimate with a global bound on second cutoff differences. -/
theorem holder_DFD2 {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 T)),
      |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ)
    (hmod : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam a - lam b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h (Dd b' (cfgX X) ν lam)) x) ≤
      ((T.L : ℝ) ^ (T.toDomSeq).sc y / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
            (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
              (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
                (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
                (Lw T α₁ Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β))) *
          Real.exp (-(δ * T.dF y y')) +
        ((T.L : ℝ) ^ (T.toDomSeq).sc y / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
            (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
              (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)))))) *
          Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
            Real.exp (-(δ * T.dF y y')) * (m1 * (2 * Λ)) +
        (Zi + Zβ) * (Real.sqrt N * (m1 *
            ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ * (2 * Λ) +
              Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ 2 * NSf T δ *
                (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y')))) +
          (T.L : ℝ) ^ (T.toDomSeq).sc y * (m1 *
            ((KDV1 T N δ α₁ β Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) +
                2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
                  (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ * (m1 * (2 * Λ))) *
                (Real.exp (7 / 8 * δ * (8 * T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y'))) +
              6 * (α₁ * T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) *
                ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ *
                    (2 * Λ) +
                  Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ 2 * NSf T δ *
                    (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) *
                    Real.exp (-(7 / 8 * δ * T.dF y y'))))) +
            m2 * ((Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) * NSf T δ *
                (2 * Λ) +
              Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ 2 * NSf T δ *
                (m1 * (2 * Λ))) * (Real.exp (7 / 8 * δ * (8 * T.L + 2)) *
                Real.exp (-(7 / 8 * δ * T.dF y y'))))))) :=
  by
    simpa only [min_eq_left hβ1] using
      holder_DFD2_on H h hh1 hm1 ((abs_nonneg _).trans (hm2 true 0 true 0 y))
        (fun b κ b' ν z _ => hm2 b κ b' ν z) hy hy' hΛ hΛm hβ0 (hβ1.trans_lt (by norm_num)) hsupp hbd hmod
        ζ hZβ hZi hζs hζb hζm b κ b' ν

end Frame

end WalkLocal
end CoreLean

end
