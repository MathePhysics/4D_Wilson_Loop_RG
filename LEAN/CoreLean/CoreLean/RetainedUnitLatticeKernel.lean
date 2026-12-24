module

public import CoreLean.RetainedUnitLatticeDecay
public import CoreLean.RetainedUnitBondFixed
public import CoreLean.LatticeExpCount

@[expose] public section

/-! # `thm:unit-lattice`(ii): the locality of the terms of the kernel of the form

The current term of `⟨B, Δ^{(n)}B'⟩` enters through the symmetric part of `C̃^{(2)}(·, ·)(c)`, which is the
polarisation of the quadratic map `C̃^{(2)}(·)(c)`. Under the hypothesis `BondHyp` at `c`, `C̃^{(2)}(B)(c)` depends on `B`
only through its restriction to the bonds of `B¹(c)` (`C̃ = g ∘ T` and `T` factors through the restriction), so the
symmetric part vanishes as soon as one of the two forms vanishes on the bonds of `B¹(c)`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `C̃^{(2)}(B, B) = C̃^{(2)}(B)`. -/
lemma Ct2bil_self {n : ℕ} [NeZero n] (V : Config N n) (B : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Ct2bil V B B y μ h = Ct2 V B y μ h := rfl

/-- **The polarisation of `C̃^{(2)}`**: `C̃^{(2)}(B, B') + C̃^{(2)}(B', B) = C̃^{(2)}(B + B') − C̃^{(2)}(B) − C̃^{(2)}(B')`. -/
lemma Ct2bil_symm_eq {n : ℕ} [NeZero n] (V : Config N n) (B B' : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Ct2bil V B B' y μ h + Ct2bil V B' B y μ h = Ct2 V (B + B') y μ h - Ct2 V B y μ h - Ct2 V B' y μ h := by
  rw [← Ct2bil_self, ← Ct2bil_self, ← Ct2bil_self, Ct2bil_add_left, Ct2bil_add_right, Ct2bil_add_right]
  abel

lemma Ct2_zero {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Ct2 V 0 y μ h = 0 := by
  simp [Ct2, secondPart]

lemma restrictC_add {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) (B B' : Form1 N n) :
    restrictC y h μ (B + B') = restrictC y h μ B + restrictC y h μ B' := by
  rw [← restrictCL_apply, map_add, restrictCL_apply, restrictCL_apply]

section Hyp

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n} (H : BondHyp G h rM y μ V u A)
include H

/-- **`C̃^{(2)}(B)(c)` depends only on the restriction of `B` to the bonds of `B¹(c)`.** -/
lemma Ct2_restrictC (hrM : 0 < rM) (B : Form1 N n) : Ct2 V B y μ h = Ct2 V (restrictC y h μ B) y μ h := by
  have hr := r0_pos (h := h) hrM
  rw [Ct2, Ct2, Ct_fun_eq H hrM, secondPart_comp _ hr (gt_analytic H hrM),
    secondPart_comp _ hr (gt_analytic H hrM), Tmap_restrictC H]

/-- **The locality of the symmetric part of `C̃^{(2)}(·, ·)(c)`**: it vanishes if one of the two forms vanishes on the
bonds of `B¹(c)`. -/
lemma Ct2bil_symm_zero (hrM : 0 < rM) {B : Form1 N n} (hB : restrictC y h μ B = 0) (B' : Form1 N n) :
    Ct2bil V B B' y μ h + Ct2bil V B' B y μ h = 0 := by
  have e1 : Ct2 V (B + B') y μ h = Ct2 V B' y μ h := by
    have h1 := Ct2_restrictC H hrM (B + B')
    have h2 := Ct2_restrictC H hrM B'
    have h3 : restrictC y h μ (B + B') = restrictC y h μ B' := by
      rw [restrictC_add, hB, zero_add]
    rw [h1, h3, ← h2]
  have e2 : Ct2 V B y μ h = 0 := by
    have h1 := Ct2_restrictC H hrM B
    rw [hB] at h1
    rw [h1, Ct2_zero]
  rw [Ct2bil_symm_eq, e1, e2, sub_zero, sub_self]

/-- **The bound of the symmetric part**, from the polarisation and `Ct2_bound`. -/
lemma Ct2bil_symm_bound (hrM : 0 < rM) (B B' : Form1 N n) :
    ‖Ct2bil V B B' y μ h + Ct2bil V B' B y μ h‖ ≤
      8 / r0 h rM ^ 2 * (normC y h μ (B + B') ^ 2 + normC y h μ B ^ 2 + normC y h μ B' ^ 2) := by
  rw [Ct2bil_symm_eq]
  have h1 := Ct2_bound H hrM (B + B')
  have h2 := Ct2_bound H hrM B
  have h3 := Ct2_bound H hrM B'
  calc ‖Ct2 V (B + B') y μ h - Ct2 V B y μ h - Ct2 V B' y μ h‖
      ≤ ‖Ct2 V (B + B') y μ h‖ + ‖Ct2 V B y μ h‖ + ‖Ct2 V B' y μ h‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 8 * normC y h μ (B + B') ^ 2 / r0 h rM ^ 2 + 8 * normC y h μ B ^ 2 / r0 h rM ^ 2 +
          8 * normC y h μ B' ^ 2 / r0 h rM ^ 2 := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end Hyp

/-! ### The current term of the bilinear form -/

section Current

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The current term of `⟨B, Δ^{(n)}B'⟩`**: `−2⟨H₁ embB(hC̃^{(2)}(B, B')), 𝐉⟩`. -/
def curBil (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  -(2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J
        (embB S n (σ.hmap fun c => Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)))) J)

lemma unitBil_eq_cur (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBil hG S n ΩD U J σ B B' =
      SequenceIndex.pairLB (oldSeq S n) N (embB S n B) (firstOp hG S n ΩD U J (embB S n B')) +
        curBil hG S n ΩD U J σ B B' + G2bil S n σ.Vref B B' := by
  unfold unitBil curBil; ring

/-- The current term evaluated at a function `D` of the coarse bonds. -/
def curOf (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (D : Fin 4 × CoarseL (hS S) S.mT S.k n → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  -(2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J (embB S n (σ.hmap D))) J)

lemma curOf_add (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (D D' : Fin 4 × CoarseL (hS S) S.mT S.k n → Mat) :
    curOf hG S n ΩD U J σ (D + D') = curOf hG S n ΩD U J σ D + curOf hG S n ΩD U J σ D' := by
  unfold curOf
  rw [hmap_add, embB_add, map_add, map_add, LinearMap.add_apply]
  ring

omit [NeZero N] in
/-- `h` sees only the values on `𝖼'`. -/
lemma hmap_eq_zero {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    (D : Fin 4 × CoarseL h m k j → Mat) (hD : ∀ c ∈ σ.cset, D c = 0) : σ.hmap D = 0 := by
  unfold CoordSetting.hmap
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [hD c hc, map_zero, map_zero]

lemma curOf_eq_zero (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (D : Fin 4 × CoarseL (hS S) S.mT S.k n → Mat)
    (hD : ∀ c ∈ σ.cset, D c = 0) : curOf hG S n ΩD U J σ D = 0 := by
  unfold curOf
  rw [hmap_eq_zero σ D hD]
  have e : embB S n (0 : Form1 N (nn (hS S) S.mT S.k n)) = 0 := by
    have := embB_smul S n 0 (0 : Form1 N (nn (hS S) S.mT S.k n))
    rwa [zero_smul, zero_smul] at this
  rw [e, map_zero, map_zero, LinearMap.zero_apply, mul_zero, neg_zero]

lemma curBil_eq_curOf (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    curBil hG S n ΩD U J σ B B' =
      curOf hG S n ΩD U J σ fun c => Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S) := rfl

/-- **The symmetric part of the current term** is the current term of the symmetric part of `C̃^{(2)}`. -/
lemma curBil_symm (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    curBil hG S n ΩD U J σ B B' + curBil hG S n ΩD U J σ B' B =
      curOf hG S n ΩD U J σ fun c => Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S) +
        Ct2bil σ.Vref B' B (cm (hS S) S.mT S.k n c) c.1 (hS S) := by
  rw [curBil_eq_curOf, curBil_eq_curOf, ← curOf_add]
  rfl

/-- **The polarisation of the current term.** -/
lemma curBil_polar (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    curBil hG S n ΩD U J σ B B' + curBil hG S n ΩD U J σ B' B =
      curBil hG S n ΩD U J σ (B + B') (B + B') - curBil hG S n ΩD U J σ B B -
        curBil hG S n ΩD U J σ B' B' := by
  have e : (fun c : Fin 4 × CoarseL (hS S) S.mT S.k n =>
      Ct2bil σ.Vref (B + B') (B + B') (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      ((fun c => Ct2bil σ.Vref B B (cm (hS S) S.mT S.k n c) c.1 (hS S)) +
        fun c => Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S) +
          Ct2bil σ.Vref B' B (cm (hS S) S.mT S.k n c) c.1 (hS S)) +
        fun c => Ct2bil σ.Vref B' B' (cm (hS S) S.mT S.k n c) c.1 (hS S) := by
    funext c
    simp only [Pi.add_apply, Ct2bil_add_left, Ct2bil_add_right]
    abel
  rw [curBil_symm, curBil_eq_curOf hG S n ΩD U J σ (B + B'), e, curOf_add, curOf_add, curBil_eq_curOf,
    curBil_eq_curOf]
  ring

/-- **The locality of the current term**: its symmetric part vanishes if at every coarse bond `c ∈ 𝖼'` one of the two
forms vanishes on the bonds of `B¹(c)`. -/
lemma curBil_symm_zero (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Form1 N (nn (hS S) S.mT S.k n))
    (hloc : ∀ c ∈ σ.cset, restrictC (cm (hS S) S.mT S.k n c) (hS S) c.1 B = 0 ∨
      restrictC (cm (hS S) S.mT S.k n c) (hS S) c.1 B' = 0) :
    curBil hG S n ΩD U J σ B B' + curBil hG S n ΩD U J σ B' B = 0 := by
  rw [curBil_symm]
  refine curOf_eq_zero hG S n ΩD U J σ _ fun c hc => ?_
  have H := coordBondHyp σ hh hm hn hc
  rcases hloc c hc with h0 | h0
  · exact Ct2bil_symm_zero H hrM h0 B'
  · rw [add_comm]; exact Ct2bil_symm_zero H hrM h0 B

end Current

/-! ### The geometry of `B¹(c)` and the support of `Cδ_bX` -/

section Geometry

open AxialReference

/-- The sites of `B¹(c)` lie within `3h + 1` of `c₋ = y` in the distance `|·|_∞` of the lattice. -/
lemma dinf_le_of_InBc {n : ℕ} [NeZero n] {y : Site n} {h : ℕ} {μ : Fin 4} {x : Site n} (hx : InBc y h μ x) :
    Blocks.dinf x y ≤ 3 * h + 1 := by
  refine Finset.sup_le fun σ _ => ?_
  rw [← rep_cast y h x σ]
  refine (Blocks.cd_intCast_le _).trans ?_
  have hb : -(h : ℤ) ≤ rep y h x σ ∧ rep y h x σ ≤ 3 * h + 1 := by
    rcases hx with hm | hp
    · have := hm σ; constructor <;> omega
    · have := hp σ
      by_cases hσ : σ = μ
      · have := this.2 hσ; constructor <;> omega
      · have := this.1 hσ; constructor <;> omega
  omega

/-- A form whose values vanish on the bonds of `B¹(c)` has zero restriction. -/
lemma restrictC_eq_zero {n : ℕ} [NeZero n] {y : Site n} {h : ℕ} {μ : Fin 4} {B : Form1 N n}
    (hB : ∀ ν z, BondBc y h μ ν z → B ν z = 0) : restrictC y h μ B = 0 := by
  funext ν z
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb, hB ν z hb]; rfl
  · rw [restrictC_of_not_bond hb]; rfl

variable [NeZero N] {G : GaugeGroup N} {h m k j : ℕ} {rM : ℝ}

/-- **The support of `Cδ_bX`**: its nonzero values lie at `b` and at the central bonds `b₀(c)`, `c ∈ 𝖼'`, of the coarse
bonds `c` with `b` a bond of `B¹(c)`. -/
lemma Cmap_deltaB_supp (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
    (hrM : 0 < rM) (b : Fin 4 × FineL h m k j) (X : Mat) {ν : Fin 4} {z : FineL h m k j}
    (hne : σ.Cmap (deltaB b X) ν z ≠ 0) :
    (ν, z) = b ∨ ∃ c ∈ σ.cset, BondBc (cm h m k j c) h c.1 b.1 b.2 ∧ (ν, z) = cb h m k j c := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hb, hc⟩ := hcon
  apply hne
  have hδ : ∀ ν' z', (ν', z') ≠ b → deltaB (N := N) b X ν' z' = 0 := fun ν' z' h' => by
    rw [deltaB_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact h' (Prod.ext h1 h2)
  have hstar : ∀ ν' z', (ν', z') ≠ b → σ.restrictStar (deltaB b X) ν' z' = 0 := fun ν' z' h' => by
    simp only [CoordSetting.restrictStar]
    split_ifs
    · exact hδ ν' z' h'
    · rfl
  simp only [CoordSetting.Cmap, Pi.sub_apply, hstar ν z hb, zero_sub, neg_eq_zero, CoordSetting.hmap,
    Finset.sum_apply]
  refine Finset.sum_eq_zero fun c hcs => ?_
  by_cases hbc : BondBc (cm h m k j c) h c.1 b.1 b.2
  · rw [deltaB_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact hc c hcs hbc (Prod.ext h1 h2)
  · have H := coordBondHyp σ hh hm hj hcs
    have hr0 : restrictC (cm h m k j c) h c.1 (σ.restrictStar (deltaB b X)) = 0 :=
      restrictC_eq_zero fun ν' z' hb' => hstar ν' z' fun e => hbc (by rw [← e]; exact hb')
    have hQ : ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar (deltaB b X)) c = 0 := by
      simp only [CoordSetting.Qt]
      rw [LQt_restrictC H hrM, hr0, map_zero, smul_zero]
    rw [hQ, map_zero, map_zero]
    rfl

omit [NeZero N] in
lemma dinf_self_zero {n : ℕ} [NeZero n] (x : Site n) : Blocks.dinf x x = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun σ _ => ?_)
  rw [sub_self, Blocks.cd_zero]

/-- **The support of `Cδ_bX` is near `b`**: a bond where it does not vanish has its first end within `2(3h + 1)` of
the first end of `b`. -/
lemma Cmap_deltaB_near (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
    (hrM : 0 < rM) (b : Fin 4 × FineL h m k j) (X : Mat) {ν : Fin 4} {z : FineL h m k j}
    (hne : σ.Cmap (deltaB b X) ν z ≠ 0) : Blocks.dinf z b.2 ≤ 2 * (3 * h + 1) := by
  rcases Cmap_deltaB_supp σ hh hm hj hrM b X hne with e | ⟨c, -, hbc, e⟩
  · rw [show z = b.2 from congrArg Prod.snd e, dinf_self_zero]; omega
  · have hz : z = zc (cm h m k j c) c.1 h := congrArg Prod.snd e
    have h1 : Blocks.dinf z (cm h m k j c) ≤ 3 * h + 1 := by
      rw [hz]
      exact dinf_le_of_InBc (bondBc_bZero (CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j hj) (cm h m k j c) c.1).1
    have h2 : Blocks.dinf b.2 (cm h m k j c) ≤ 3 * h + 1 := dinf_le_of_InBc hbc.1
    have := Blocks.dinf_triangle z (cm h m k j c) b.2
    rw [Blocks.dinf_comm (cm h m k j c) b.2] at this
    omega

/-- **The two fields are separated at every coarse bond** if their bonds are farther apart than `6(3h + 1)`: at every
`c ∈ 𝖼'` one of `Cδ_bX`, `Cδ_{b'}Y` vanishes on the bonds of `B¹(c)`. -/
lemma Cmap_deltaB_separated (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
    (hrM : 0 < rM) (b b' : Fin 4 × FineL h m k j) (X Y : Mat) (hfar : 6 * (3 * h + 1) < Blocks.dinf b.2 b'.2) :
    ∀ c ∈ σ.cset, restrictC (cm h m k j c) h c.1 (σ.Cmap (deltaB b X)) = 0 ∨
      restrictC (cm h m k j c) h c.1 (σ.Cmap (deltaB b' Y)) = 0 := by
  intro c _
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have ex : ∀ {B : Form1 N (MultiscaleAverages.nn h m k j)}, restrictC (cm h m k j c) h c.1 B ≠ 0 →
      ∃ ν z, BondBc (cm h m k j c) h c.1 ν z ∧ B ν z ≠ 0 := fun hB => by
    by_contra hno
    push_neg at hno
    exact hB (restrictC_eq_zero hno)
  obtain ⟨ν, z, hbz, hz⟩ := ex h1
  obtain ⟨ν', z', hbz', hz'⟩ := ex h2
  have d1 := Cmap_deltaB_near σ hh hm hj hrM b X hz
  have d2 := Cmap_deltaB_near σ hh hm hj hrM b' Y hz'
  have d3 : Blocks.dinf z (cm h m k j c) ≤ 3 * h + 1 := dinf_le_of_InBc hbz.1
  have d4 : Blocks.dinf z' (cm h m k j c) ≤ 3 * h + 1 := dinf_le_of_InBc hbz'.1
  have t1 := Blocks.dinf_triangle b.2 z b'.2
  have t2 := Blocks.dinf_triangle z (cm h m k j c) b'.2
  have t3 := Blocks.dinf_triangle (cm h m k j c) z' b'.2
  rw [Blocks.dinf_comm b.2 z] at t1
  rw [Blocks.dinf_comm (cm h m k j c) z'] at t3
  omega

end Geometry

section CurrentLocal

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **(E3), the locality of the current term of the matrix**: for coordinates whose bonds are farther apart than
`6(3h + 1)`, the symmetric part of the current term of `⟨Cδ_{b_i}e_{a_i}, Δ^{(n)}Cδ_{b_j}e_{a_j}⟩` vanishes. -/
theorem curBil_fld_far (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    (i i' : Idx hG S n σ Λ) (hfar : 6 * (3 * hS S + 1) < Blocks.dinf i.1.1.2 i'.1.1.2) :
    curBil hG S n ΩD U J σ (σ.Cmap (fld hG S n σ Λ i)) (σ.Cmap (fld hG S n σ Λ i')) +
      curBil hG S n ΩD U J σ (σ.Cmap (fld hG S n σ Λ i')) (σ.Cmap (fld hG S n σ Λ i)) = 0 :=
  curBil_symm_zero hG S n hn hh hm ΩD U J hrM σ _ _
    (Cmap_deltaB_separated σ hh hm hn hrM i.1.1 i'.1.1 _ _ hfar)

omit [NeZero N] in
/-- `ntr(0 · Y) = 0` and `ntr(X · 0) = 0`. -/
lemma ntr_mul_eq_zero {X Y : Mat} (h : X = 0 ∨ Y = 0) : ntr (X * Y) = 0 := by
  rcases h with h | h <;> simp [h, ntr]

/-- **(E2), the locality of `𝐆^{(2)}`**: for coordinates whose bonds are farther apart than `6(3h + 1)`,
`𝐆^{(2)}(Cδ_{b_i}e_{a_i}, Cδ_{b_j}e_{a_j}) = 0`: in every block one of the two fields vanishes, and `B̃(y, x)` sees the
block of `y` only (`Btil_zero_of_block`). -/
theorem G2bil_fld_far (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (V : Config N (nn (hS S) S.mT S.k n))
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ)
    (hfar : 6 * (3 * hS S + 1) < Blocks.dinf i.1.1.2 i'.1.1.2) :
    G2bil S n V (σ.Cmap (fld hG S n σ Λ i)) (σ.Cmap (fld hG S n σ Λ i')) = 0 := by
  classical
  have hn2 := CoreLean.MultiscaleAverages.four_mul_add_two_le_nn (hS S) S.mT S.k n hn
  unfold G2bil
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ntr_mul_eq_zero ?_
  set w := up (hS S) S.mT S.k n y
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have ex : ∀ {B : Form1 N (nn (hS S) S.mT S.k n)}, Btil V w (hS S) x B ≠ 0 →
      ∃ ρ z, AxialReference.Bm w (hS S) z ∧ B ρ z ≠ 0 := fun hB => by
    by_contra hno
    push_neg at hno
    exact hB (Btil_zero_of_block hn2 V w x _ fun ρ z hz _ => hno ρ z hz)
  obtain ⟨ρ, z, hz, hz0⟩ := ex h1
  obtain ⟨ρ', z', hz', hz0'⟩ := ex h2
  have d1 := Cmap_deltaB_near σ hh hm hn hrM i.1.1 _ hz0
  have d2 := Cmap_deltaB_near σ hh hm hn hrM i'.1.1 _ hz0'
  have d3 : Blocks.dinf z w ≤ 3 * hS S + 1 := dinf_le_of_InBc (μ := 0) (Or.inl hz)
  have d4 : Blocks.dinf z' w ≤ 3 * hS S + 1 := dinf_le_of_InBc (μ := 0) (Or.inl hz')
  have t1 := Blocks.dinf_triangle i.1.1.2 z i'.1.1.2
  have t2 := Blocks.dinf_triangle z w i'.1.1.2
  have t3 := Blocks.dinf_triangle w z' i'.1.1.2
  rw [Blocks.dinf_comm i.1.1.2 z] at t1
  rw [Blocks.dinf_comm w z'] at t3
  omega

end CurrentLocal

end RetainedUnit
end CoreLean

end
