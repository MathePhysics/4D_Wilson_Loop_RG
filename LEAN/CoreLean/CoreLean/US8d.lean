module

public import CoreLean.SupW1
public import CoreLean.UnitFormFamilies
public import CoreLean.MW2a
public import CoreLean.MW2e5
public import CoreLean.US8c

@[expose] public section

/-! # `lem:unit-second-entry`, US8d: the geometry of a term of the current near the first cube

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current", with the computation of the proof of
`lem:minimiser-walks`(iv): "the first ends of the bonds `b₀(c)`, which lie in `□₀`, in the place of `c₋`, and the factor
`a_n³` in the place of `a_ca_{j(y')}`". A box `Δ'_c` one of whose blocks contains the first end `x ∈ □̃₀⁰` of a bond of the
layer `n` lies in `□̃₀⁴` (`box_sub_enl4_of0`, the argument of `box_sub_enl4` with `x ∈ □̃⁰` in the place of
`h_□(x) ≠ 0`), and two of its points are at the weighted distance at most `12L⁴` (`box_dF_le`: the box has the diameter
`3La_n ≤ 3L³a_{j(□₀)}`, `dF_near_le`). The chain of a term with the exponent `0` (`term_chain0`, `term_chain` with
`a_c³` in the place of `a_ca_{j(y')}a_{j(y)}^{-1}`): `a_c³‖w(c)‖ΣN ≤ BL^{12}C₁e^{(2D₁+D₂)/4}Σe^{-δd_ω̂/4}N`.
* `box_sub_enl4_of0`, `box_dF_le`, `term_chain0`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ}

lemma box_sub_enl4_of0 (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR2 : 2 * S.L ≤ S.R) (hML : S.L ^ 3 ≤ S.L ^ S.mM)
    (y : Site (nn (hS S) S.mT S.k n)) {x : Site (SequenceAverages.N0 S)} {z₁ : Site (nn (hS S) S.mT S.k n)}
    (hz₁ : z₁ ∈ DeltaP y (hS S)) (hx1 : x ∈ blockN S n z₁) (hx0 : x ∈ enl q 0)
    (hsc : n ≤ S.toDomSeq.sc x + 1) :
    (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ enl q 4 := by
  intro w hw
  simp only [Set.mem_iUnion] at hw
  obtain ⟨z₂, hz₂, hw2⟩ := hw
  have hd : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
    have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hx0
    push_cast at h; linarith
  have hj := (scale_of_enl0 hD hq hR2 hx0).2
  have hnj : n ≤ (q.1 : ℕ) + 2 := by omega
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos (q.1 : ℕ)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have han : sp S.L S.k n ≤ (S.L : ℝ) ^ 2 * sp S.L S.k (q.1 : ℕ) := by
    unfold sp
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by unfold eta; positivity)
  have hz12 : Blocks.dinf z₂ z₁ ≤ 6 * hS S + 2 := by
    have h1 : Blocks.dinf z₂ y ≤ 3 * hS S + 1 := hz₂
    have h2 : Blocks.dinf z₁ y ≤ 3 * hS S + 1 := hz₁
    have := Blocks.dinf_triangle z₂ y z₁
    rw [Blocks.dinf_comm y z₁] at this
    omega
  have hlp : dist (levelPoint S n z₂) (levelPoint S n z₁) ≤ ((6 * hS S + 2 : ℕ) : ℝ) * sp S.L S.k n := by
    rw [dist_levelPoint S hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz12) hspn.le
  push_cast at hlp
  have hw' : dist (S.ef w) (levelPoint S n z₂) ≤ sp S.L S.k n / 2 := hw2
  have hx' : dist (S.ef x) (levelPoint S n z₁) ≤ sp S.L S.k n / 2 := hx1
  have hLh : (S.L : ℝ) = 2 * hS S + 1 := by exact_mod_cast L_eq S
  have hML' : (S.L : ℝ) ^ 3 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hML
  have hbox : (6 * (hS S : ℝ) + 3) * sp S.L S.k n ≤ 3 * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (q.1 : ℕ)) := by
    have e : (6 * (hS S : ℝ) + 3) = 3 * (S.L : ℝ) := by rw [hLh]; ring
    rw [e]
    calc 3 * (S.L : ℝ) * sp S.L S.k n ≤ 3 * (S.L : ℝ) * ((S.L : ℝ) ^ 2 * sp S.L S.k (q.1 : ℕ)) :=
          mul_le_mul_of_nonneg_left han (by positivity)
      _ = 3 * ((S.L : ℝ) ^ 3 * sp S.L S.k (q.1 : ℕ)) := by ring
      _ ≤ 3 * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (q.1 : ℕ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hML' hspj.le) (by norm_num)
  have hM0 : 0 ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (q.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) hspj.le
  show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  unfold sM at hd ⊢
  have a1 := dist_triangle (S.ef w) (levelPoint S n z₂) (cubeC hM hR (q := q))
  have a2 := dist_triangle (levelPoint S n z₂) (levelPoint S n z₁) (cubeC hM hR (q := q))
  have a3 := dist_triangle (levelPoint S n z₁) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm (levelPoint S n z₁) (S.ef x)] at a3
  have h10 : (((4 : ℕ) : ℝ) + 1) = 5 := by norm_num
  rw [h10]
  linarith [a1, a2, a3, hw', hlp, hx', hd, hbox, hM0]


/-- **Two points of a box `Δ'_y` meeting `□̃⁰` at the first end `x` of a bond of the layer `n` are at the weighted
distance at most `12L⁴`.** -/
lemma box_dF_le (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR2 : 2 * S.L ≤ S.R) (hML : S.L ^ 3 ≤ S.L ^ S.mM)
    (hRL : 16 * S.L ≤ S.R) (y : Site (nn (hS S) S.mT S.k n)) {x : Site (SequenceAverages.N0 S)}
    {z₁ : Site (nn (hS S) S.mT S.k n)} (hz₁ : z₁ ∈ DeltaP y (hS S)) (hx1 : x ∈ blockN S n z₁) (hx0 : x ∈ enl q 0)
    (hsc : n ≤ S.toDomSeq.sc x + 1) {u v : Site (SequenceAverages.N0 S)}
    (hu : u ∈ ⋃ z ∈ DeltaP y (hS S), blockN S n z) (hv : v ∈ ⋃ z ∈ DeltaP y (hS S), blockN S n z) :
    S.dF u v ≤ 12 * (S.L : ℝ) ^ 4 := by
  have hbox := box_sub_enl4_of0 S hn hD hq hR2 hML y hz₁ hx1 hx0 hsc
  obtain ⟨zu, hzu, hu'⟩ := Set.mem_iUnion₂.1 hu
  obtain ⟨zv, hzv, hv'⟩ := Set.mem_iUnion₂.1 hv
  have hd := box_dist_le S hn hzu hzv hu' hv'
  have hj := (scale_of_enl0 hD hq hR2 hx0).2
  have hnj : n ≤ (q.1 : ℕ) + 2 := by omega
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have han : sp S.L S.k n ≤ (S.L : ℝ) ^ 2 * sp S.L S.k (q.1 : ℕ) := by
    unfold sp
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by unfold eta; positivity)
  have hL0 : (0 : ℝ) ≤ S.L := by positivity
  have hyy : (Blocks.dinf u v : ℝ) * eta S.L S.k ≤ (3 * (S.L : ℝ) ^ 3) * sp S.L S.k (q.1 : ℕ) := by
    rw [dinf_eta_eq_dist hM hR u v]
    calc dist (S.ef u) (S.ef v) ≤ 3 * S.L * sp S.L S.k n := hd
      _ ≤ 3 * S.L * ((S.L : ℝ) ^ 2 * sp S.L S.k (q.1 : ℕ)) := mul_le_mul_of_nonneg_left han (by positivity)
      _ = (3 * (S.L : ℝ) ^ 3) * sp S.L S.k (q.1 : ℕ) := by ring
  have h1 := dF_near_le hD hq hRL (hbox hu) (hbox hv) (by positivity) hyy
  calc S.dF u v ≤ 4 * (3 * (S.L : ℝ) ^ 3) * S.L := h1
    _ = 12 * (S.L : ℝ) ^ 4 := by ring

section Chain

open Transports SmallFieldBlocks

variable [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- `a_c ≤ L³a_{j(c₋)}` when `j(c) ≤ j(c₋) + 1`. -/
lemma ac_le_vbs (c : SequenceIndex.LBond S) (hc : c.scale ≤ S.toDomSeq.sc (cm c) + 1) :
    c.ac ≤ (S.L : ℝ) ^ 3 * vectorBlockSpacing S (cm c) := by
  have h := scale_ratio_le c (cm c) (cm c) hc (Nat.le_succ _) (Nat.le_succ _)
  have hv := vectorBlockSpacing_pos S (cm c)
  have h2 : c.ac * vectorBlockSpacing S (cm c) ^ 2 ≤ ((S.L : ℝ) ^ 3 * vectorBlockSpacing S (cm c)) *
      vectorBlockSpacing S (cm c) ^ 2 := by
    calc c.ac * vectorBlockSpacing S (cm c) ^ 2 = c.ac * vectorBlockSpacing S (cm c) * vectorBlockSpacing S (cm c) := by
          ring
      _ ≤ (S.L : ℝ) ^ 3 * vectorBlockSpacing S (cm c) ^ 3 := h
      _ = _ := by ring
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- **The chain of a term of the current** (exponent `0`). -/
lemma term_chain0 (ω : RWalk hD RW) (c : SequenceIndex.LBond S) (y : Bp S) {δ Bc C1 D1 D2 : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4) (hBc : 0 ≤ Bc)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (Rm near : Finset (Bp S)) (Nf : Bp S → ℝ) (hN : ∀ y', 0 ≤ Nf y')
    (w : ℝ) (hw : w ≤ Bc * ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ))
    (hc1 : ∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) ≤ C1)
    (hd1 : S.dF y.1 (cm c) ≤ D1) (hd2 : ∀ y' ∈ near, S.dF y.1 y'.1 ≤ D2)
    (hsc : c.scale ≤ S.toDomSeq.sc (cm c) + 1) :
    c.ac ^ 3 * w * ∑ y' ∈ near, Nf y' ≤
      Bc * (S.L : ℝ) ^ 12 * C1 * Real.exp ((2 * D1 + D2) / 4) *
        ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' := by
  set k := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hkdef
  set vcm := vectorBlockSpacing S (cm c)
  have hvcm : 0 < vcm := vectorBlockSpacing_pos S _
  have hac := c.ac_pos
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set E0 := Real.exp ((2 * D1 + D2) / 4)
  have hratio : c.ac ^ 3 * vcm ^ (-3 : ℤ) ≤ (S.L : ℝ) ^ 9 := by
    have h1 := ac_le_vbs c hsc
    rw [zpow_neg, zpow_ofNat]
    have h3 : c.ac ^ 3 ≤ ((S.L : ℝ) ^ 3 * vcm) ^ 3 := pow_le_pow_left₀ hac.le h1 3
    calc c.ac ^ 3 * (vcm ^ 3)⁻¹ ≤ ((S.L : ℝ) ^ 3 * vcm) ^ 3 * (vcm ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (S.L : ℝ) ^ 9 := by field_simp
  have key : ∀ y3 ∈ Rm, ∀ y' ∈ near,
      c.ac ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) * Nf y' ≤
        (S.L : ℝ) ^ 12 * E0 * (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) *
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
    have he0 : 0 ≤ Real.exp (-(δ * ω.dist (cm c) y3.1)) := (Real.exp_pos _).le
    have hN' := hN y'
    have hvz : 0 ≤ vcm ^ (-3 : ℤ) := (zpow_pos hvcm _).le
    calc c.ac ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) * Nf y'
        ≤ c.ac ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) *
            ((S.L : ℝ) ^ 3 * vcm ^ (-3 : ℤ) * Real.exp (3 * k * S.dF (cm c) y3.1))) * Nf y' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv3 he0)
            (by positivity)) hN'
      _ = (S.L : ℝ) ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
            (c.ac ^ 3 * vcm ^ (-3 : ℤ)) * Nf y' := by ring
      _ ≤ (S.L : ℝ) ^ 3 * (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
            Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1))) * (S.L : ℝ) ^ 9 * Nf y' := by
          have h0 : 0 ≤ c.ac ^ 3 * vcm ^ (-3 : ℤ) := mul_nonneg (by positivity) hvz
          have h1 : 0 ≤ Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
              Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) := by positivity
          have hm := mul_le_mul hch hratio h0 h1
          have hL3 : (0 : ℝ) ≤ (S.L : ℝ) ^ 3 := by positivity
          calc (S.L : ℝ) ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
                (c.ac ^ 3 * vcm ^ (-3 : ℤ)) * Nf y'
              = (S.L : ℝ) ^ 3 * ((Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
                (c.ac ^ 3 * vcm ^ (-3 : ℤ))) * Nf y' := by ring
            _ ≤ (S.L : ℝ) ^ 3 * ((Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
                Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1))) * (S.L : ℝ) ^ 9) * Nf y' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hL3) hN'
            _ = _ := by ring
      _ = _ := by ring
  have hsum0 : 0 ≤ ∑ y' ∈ near, Nf y' := Finset.sum_nonneg fun y' _ => hN y'
  calc c.ac ^ 3 * w * ∑ y' ∈ near, Nf y'
      ≤ c.ac ^ 3 * (Bc * ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          ∑ y' ∈ near, Nf y' := by gcongr
    _ = Bc * (c.ac ^ 3 * ((∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) *
          vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) * ∑ y' ∈ near, Nf y')) := by ring
    _ = Bc * ∑ y3 ∈ Rm, ∑ y' ∈ near, c.ac ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) *
          vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) * Nf y' := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine congrArg (Bc * ·) (Finset.sum_congr rfl fun y3 _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ Bc * ∑ y3 ∈ Rm, ∑ y' ∈ near, (S.L : ℝ) ^ 12 * E0 * (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) *
          (Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y')) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y3 hy3 => Finset.sum_le_sum fun y' hy' => key y3 hy3 y' hy') hBc
    _ = Bc * (S.L : ℝ) ^ 12 * E0 * ((∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1))) *
          ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y') := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y3 _ => Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ Bc * (S.L : ℝ) ^ 12 * E0 * (C1 * ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y') := by
        have : 0 ≤ ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' :=
          Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hN y')
        gcongr
    _ = _ := by ring

end Chain

end WalkFamilies
end CoreLean

end
