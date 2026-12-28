module

public import CoreLean.SupW1
public import CoreLean.MW2a
public import CoreLean.MW2e5

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the chain of a term

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10437–10447): with the bound
`‖(𝒯_κ𝔰_𝐉)(c)‖ ≤ B Σ_{y''} e^{-δ d_ω(c₋, y'')}a_{j(y'')}^{-3}` of the data at `c` (the (W1) bound of `𝒯_κ` and the bound
of the second entry), and the sum `Σ_{y'} a_{j(y')}N_{y'}(A)` over the blocks `y'` meeting the support of `c`,
`a_c‖(𝒯_κ𝔰_𝐉)(c)‖Σ_{y'}a_{j(y')}N_{y'}(A) ≤ BL⁶C₁e^{(2D₁+D₂)/4}a_{j(y)}^{-1}Σ_{y'}e^{-δd_ω̂(y, y')/4}N_{y'}(A)`,
`C₁` the bound of `Σ_{y''}e^{-δd(c₋, y'')/4}` (`eq:summation`), `D₁ ≥ d(y, c₋)`, `D₂ ≥ d(y, y')`.
* `term_chain`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The chain of a term of `Δ^{(2)}_κ`.** -/
lemma term_chain (ω : RWalk hD RW) (c : SequenceIndex.LBond S) (y : Bp S) {δ Bc C1 D1 D2 : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4) (hBc : 0 ≤ Bc)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (Rm near : Finset (Bp S)) (Nf : Bp S → ℝ) (hN : ∀ y', 0 ≤ Nf y')
    (w : ℝ) (hw : w ≤ Bc * ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ))
    (hc1 : ∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) ≤ C1)
    (hd1 : S.dF y.1 (cm c) ≤ D1) (hd2 : ∀ y' ∈ near, S.dF y.1 y'.1 ≤ D2)
    (hsc : c.scale ≤ S.toDomSeq.sc (cm c) + 1) (hsy : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc (cm c) + 1)
    (hsy' : ∀ y' ∈ near, S.toDomSeq.sc y'.1 ≤ S.toDomSeq.sc (cm c) + 1) :
    c.ac * w * ∑ y' ∈ near, vectorBlockSpacing S y'.1 * Nf y' ≤
      Bc * (S.L : ℝ) ^ 6 * C1 * Real.exp ((2 * D1 + D2) / 4) * vectorBlockSpacing S y.1 ^ (-1 : ℤ) *
        ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' := by
  set k := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hkdef
  set vcm := vectorBlockSpacing S (cm c)
  set vy := vectorBlockSpacing S y.1
  have hvcm : 0 < vcm := vectorBlockSpacing_pos S _
  have hvy : 0 < vy := vectorBlockSpacing_pos S _
  have hac := c.ac_pos
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set E0 := Real.exp ((2 * D1 + D2) / 4)
  -- the bound of one pair `(y'', y')`
  have key : ∀ y3 ∈ Rm, ∀ y' ∈ near,
      c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          (vectorBlockSpacing S y'.1 * Nf y') ≤
        (S.L : ℝ) ^ 6 * E0 * vy ^ (-1 : ℤ) * (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) *
          (Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y')) := by
    intro y3 _ y' hy'
    have hv3 := vbs_inv_cube_le (S := S) (cm c) y3.1
    have hD := dF_le_dist ω (cm c) y3.1
    have hDh : ω.double.dist y.1 y'.1 ≤ 2 * D1 + 2 * ω.dist (cm c) y3.1 + D2 := by
      have h1 := RWalk.double_dist_le ω y.1 y'.1 y3.1
      have h2 := RWalk.dist_le_dF_add ω y.1 (cm c) y3.1
      have h3 := hd2 y' hy'
      linarith
    have hch := exp_chain (k := k) hδ hδ1 hk (S.dF_nonneg (cm c) y3.1) hD hDh hD1 hD2
    have hsr := scale_ratio_le c y.1 y'.1 hsc hsy (hsy' y' hy')
    have hratio : c.ac * vcm ^ (-3 : ℤ) * vectorBlockSpacing S y'.1 ≤ (S.L : ℝ) ^ 3 * vy ^ (-1 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_one]
      have hv' := vectorBlockSpacing_pos S y'.1
      have hvy0 := hvy.ne'
      have hvcm0 := hvcm.ne'
      calc c.ac * (vcm ^ 3)⁻¹ * vectorBlockSpacing S y'.1
          = (c.ac * vectorBlockSpacing S y'.1 * vy) * ((vcm ^ 3)⁻¹ * vy⁻¹) := by field_simp
        _ ≤ ((S.L : ℝ) ^ 3 * vcm ^ 3) * ((vcm ^ 3)⁻¹ * vy⁻¹) :=
          mul_le_mul_of_nonneg_right hsr (by positivity)
        _ = (S.L : ℝ) ^ 3 * vy⁻¹ := by field_simp
    have he0 : 0 ≤ Real.exp (-(δ * ω.dist (cm c) y3.1)) := (Real.exp_pos _).le
    have hN' := hN y'
    have hvz : 0 ≤ vcm ^ (-3 : ℤ) := (zpow_pos hvcm _).le
    have hVN : 0 ≤ vectorBlockSpacing S y'.1 * Nf y' := mul_nonneg (vectorBlockSpacing_pos S _).le hN'
    calc c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          (vectorBlockSpacing S y'.1 * Nf y')
        ≤ c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) *
            ((S.L : ℝ) ^ 3 * vcm ^ (-3 : ℤ) * Real.exp (3 * k * S.dF (cm c) y3.1))) *
            (vectorBlockSpacing S y'.1 * Nf y') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv3 he0) hac.le) hVN
      _ = (S.L : ℝ) ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
            (c.ac * vcm ^ (-3 : ℤ) * vectorBlockSpacing S y'.1) * Nf y' := by ring
      _ ≤ (S.L : ℝ) ^ 3 * (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
            Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1))) * ((S.L : ℝ) ^ 3 * vy ^ (-1 : ℤ)) * Nf y' := by
          have h0 : 0 ≤ c.ac * vcm ^ (-3 : ℤ) * vectorBlockSpacing S y'.1 :=
            mul_nonneg (mul_nonneg hac.le hvz) (vectorBlockSpacing_pos S _).le
          have h1 : 0 ≤ Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
              Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) := by positivity
          have hm := mul_le_mul hch hratio h0 h1
          have hL3 : (0 : ℝ) ≤ (S.L : ℝ) ^ 3 := by positivity
          calc (S.L : ℝ) ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
                (c.ac * vcm ^ (-3 : ℤ) * vectorBlockSpacing S y'.1) * Nf y'
              = (S.L : ℝ) ^ 3 * ((Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
                (c.ac * vcm ^ (-3 : ℤ) * vectorBlockSpacing S y'.1)) * Nf y' := by ring
            _ ≤ (S.L : ℝ) ^ 3 * ((Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
                Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1))) * ((S.L : ℝ) ^ 3 * vy ^ (-1 : ℤ))) * Nf y' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hL3) hN'
            _ = _ := by ring
      _ = _ := by ring
  -- the sums
  have hsum0 : 0 ≤ ∑ y' ∈ near, vectorBlockSpacing S y'.1 * Nf y' :=
    Finset.sum_nonneg fun y' _ => mul_nonneg (vectorBlockSpacing_pos S _).le (hN y')
  have hE : 0 ≤ ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) :=
    Finset.sum_nonneg fun y3 _ => mul_nonneg (Real.exp_pos _).le (zpow_pos (vectorBlockSpacing_pos S _) _).le
  have hsumh0 : 0 ≤ ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' :=
    Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hN y')
  have hvy1 : 0 ≤ vy ^ (-1 : ℤ) := (zpow_pos hvy _).le
  calc c.ac * w * ∑ y' ∈ near, vectorBlockSpacing S y'.1 * Nf y'
      ≤ c.ac * (Bc * ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          ∑ y' ∈ near, vectorBlockSpacing S y'.1 * Nf y' := by gcongr
    _ = Bc * (c.ac * ((∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          ∑ y' ∈ near, vectorBlockSpacing S y'.1 * Nf y')) := by ring
    _ = Bc * ∑ y3 ∈ Rm, ∑ y' ∈ near, c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) *
          vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) * (vectorBlockSpacing S y'.1 * Nf y') := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine congrArg (Bc * ·) (Finset.sum_congr rfl fun y3 _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ Bc * ∑ y3 ∈ Rm, ∑ y' ∈ near, (S.L : ℝ) ^ 6 * E0 * vy ^ (-1 : ℤ) *
          (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) *
            (Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y')) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y3 hy3 => Finset.sum_le_sum fun y' hy' => key y3 hy3 y' hy') hBc
    _ = Bc * (S.L : ℝ) ^ 6 * E0 * vy ^ (-1 : ℤ) *
          ((∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1))) *
            ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y') := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y3 _ => Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ Bc * (S.L : ℝ) ^ 6 * E0 * vy ^ (-1 : ℤ) *
          (C1 * ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y') := by
        gcongr
    _ = _ := by ring

end WalkFamilies
end CoreLean

end
