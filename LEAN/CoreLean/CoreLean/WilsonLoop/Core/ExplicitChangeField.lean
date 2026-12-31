module

public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.EvalPairGauge
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# Changing the gauge field in the explicit conditions

Core `def:evaluation-pairs`, (E1), (E3), (E4), and the changes of gauge field in
`prop:third-pair` and `prop:membership-chain`. The two entries of the pair are fixed.
The logarithm is taken in the order `exp(i a₀ A) exp(-i a₀ 𝔢)`. The two changes of
covariant difference are absorbed by the third form of the second entry.

* `FieldChangeSize` measures the change near each site in the unit of its layer.
* `ExplicitConditions.changeField_of_le` allows any new factors and radii
  providing room for an absolute increase of `10 ε` in both products.
* `ExplicitConditions.changeField` keeps the radii, and
  `ExplicitConditions.changeField_radii` gives the two enlarged radii directly.
* `ExplicitConditions.changeField_gauge` includes the final real transformation.
* `ExplicitConditions.changeField_analyticAt` and `ExplicitConditions.changeField_real`
  give the four clauses for families on the sets where the forms are read.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths RetainedGauge Transports GridMaps PairTerms

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {βd CJ : ℝ} {d ρ₀ ρ₁ m : ℕ → ℝ}
  {W U U' : Config N (SequenceAverages.N0 S)} {J A 𝔢 p : Form1 N (SequenceAverages.N0 S)}
  {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
  {ε : ℕ → Site (SequenceAverages.N0 S) → ℝ}

variable (S) in
/-- The new third form in (E4) of Core `def:evaluation-pairs`. -/
def changedThirdForm (U U' : Cfg) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Forms) : Forms :=
  fun μ x ↦ p μ x + (Ds2 (aC S) U K μ x - Ds2 (aC S) U' K μ x) +
    (D0 (aC S) U ψ μ x - D0 (aC S) U' ψ μ x)

variable (S) in
/-- Local bounds for a change of gauge field in Core `def:evaluation-pairs`.
Use the spacing at the first site throughout the ball, including across layers.
Only the first site needs a bound on the covariant differences. -/
structure FieldChangeSize (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (j : ℕ) (X : Set (Tor (ellT S.L S.mT)))
    (U : Cfg) (𝔢 : Forms) (ε : ℕ → Fine → ℝ) : Prop where
  small : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X → ε i x ∈ Set.Icc 0 (1 / 1024)
  near : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X → ∀ μ y, y ∈ bondsOf (fineSet S X) μ →
    dist (S.ef x) (S.ef y) ≤ sp S.L S.k i → sp S.L S.k i * ‖𝔢 μ y‖ ≤ ε i x
  grad : ∀ i x, InLayer S Ω j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x →
    sp S.L S.k i ^ 2 * ‖gradU (aC S) U 𝔢 (μ, ν) x‖ ≤ ε i x

variable {i : ℕ} {x : Site (SequenceAverages.N0 S)} {μ ν : Fin 4}

omit [NeZero N] in
private theorem fieldChange_here (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hx : InLayer S Ω j i x) (hb : x ∈ bondsOf (fineSet S X) μ) :
    sp S.L S.k i * ‖𝔢 μ x‖ ≤ ε i x :=
  hs.near i x hx hb.1 μ x hb (by rw [dist_self]; exact (Lattices.sp_pos S.Lpos i).le)

omit [NeZero N] in
private theorem fieldChange_next (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hx : InLayer S Ω j i x) (hp : PlaqIn (fineSet S X) μ ν x) :
    sp S.L S.k i * ‖𝔢 ν (x + unit _ μ)‖ ≤ ε i x :=
  hs.near i x hx hp.1 ν _ ⟨hp.2.1, hp.2.2.2⟩
    (by rw [dist_comm]; exact (WalkFamilies.dist_ef_add_unit x μ).trans (WalkFamilies.a0_le_sp i))

/-- The two transports in (E4) of Core `def:evaluation-pairs` differ by at most
`d₁(x,x') ε(i,x) / Lⁱ`. Both ends of every step belong to the pair box. -/
theorem FieldChangeSize.hol_sub_le (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hj : j ≤ S.k) (hx : InLayer S Ω j i x) (hxX : x ∈ fineSet S X)
    {x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} {O : Finset (Fin 4 → ℤ)}
    (hO : O.Nonempty) (hz : 0 ∈ O) (hbox : pairBox S O hO x x' ⊆ X)
    (hd : Blocks.d1 x x' ≤ S.L ^ i) (hγ : IsShortest x x' γ) :
    ‖(U'.hol γ : Matrix (Fin N) (Fin N) ℂ) - (U.hol γ : Matrix (Fin N) (Fin N) ℂ)‖ ≤
      (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i * ε i x := by
  have ha := a0_pos S
  have hpos : 0 < (S.L : ℝ) ^ i := pow_pos (by exact_mod_cast S.Lpos) _
  have hdist (z : Fine) (h : Blocks.d1 x z + Blocks.d1 z x' = Blocks.d1 x x') :
      dist (S.ef x) (S.ef z) ≤ sp S.L S.k i := by
    rw [WalkFamilies.dist_ef_le_dinf, WalkFamilies.sp_eq_a0]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    exact_mod_cast (Blocks.dinf_le_d1 x z).trans ((Nat.le_of_add_right_le h.le).trans hd)
  have hbond (κ : Fin 4) (y : Fine) (hb : y ∈ bondsOf (fineSet S X) κ)
      (hy : dist (S.ef x) (S.ef y) ≤ sp S.L S.k i) :
      ‖(U' κ y : Mat) - (U κ y : Mat)‖ ≤ ε i x / (S.L : ℝ) ^ i := by
    have hsa : IsSelfAdjoint (aC S • 𝔢 κ y) := (G.smul_mem_lie (he κ y hb) (a0 S)).1
    rw [hmove κ y hb, expMul, mul_smul, Units.val_mul, ← sub_one_mul,
      CStarRing.norm_mul_mem_unitary _ (G.unitary _ (hU κ y))]
    refine (norm_expU_I_smul_sub_one_le hsa).trans ?_
    rw [norm_real_smul ha.le, le_div_iff₀ hpos, mul_comm, ← mul_assoc, ← WalkFamilies.sp_eq_a0]
    exact hs.near i x hx hxX κ y hb hy
  have hv (V : Cfg) (hV : ∀ μ x, V μ x ∈ G.carrier) (b : Bond (SequenceAverages.N0 S)) :
      ‖(V.val b : Mat)‖ ≤ 1 :=
    IsU.norm_le_one (G.unitary _ (WalkFamilies.val_mem_G G hV b))
  refine (Config.norm_hol_sub_hol_le (γ := γ) (t := ε i x / (S.L : ℝ) ^ i)
    (fun b _ ↦ hv U hU b) (fun b _ ↦ hv U' hU' b) ?_).trans_eq (by rw [hγ.2.2]; ring)
  intro b hb
  obtain ⟨hy, hy'⟩ := shortest_pairBox S hO hz hγ (fourD1_lt S (hx.le.trans hj) hd) b hb
  obtain ⟨h1, h2⟩ := between_of_shortest hγ b hb
  obtain ⟨y, κ, s⟩ := b
  cases s
  · simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [norm_inv_sub_inv_of_isU (G.unitary _ (hU' _ _)) (G.unitary _ (hU _ _))]
    exact hbond κ (y - unit _ κ) ⟨hbox hy', by rw [sub_add_cancel]; exact hbox hy⟩ (hdist _ h2)
  · exact hbond κ y ⟨hbox hy, hbox hy'⟩ (hdist _ h1)

omit [NeZero N] in
/-- In (E4) the old Hölder bound controls the far end of the path in the
units of the first site, even across layers. -/
private theorem fieldChange_far {V : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hV : V ∈ G.carrier)
    {F F' : Matrix (Fin N) (Fin N) ℂ} {B a t : ℝ} (hβ : 0 ≤ βd) (ht : 0 < t) (ht1 : t ≤ 1)
    (h1 : a ^ 2 * ‖F‖ ≤ B) (h2 : a ^ 2 * (t ^ (-βd) * ‖Ad V F' - F‖) ≤ B) :
    a ^ 2 * ‖F'‖ ≤ 2 * B := by
  have hw : 1 ≤ t ^ (-βd) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (neg_nonpos.2 hβ)
  rw [← G.opNorm_Ad hV F']
  have h3 := mul_le_mul_of_nonneg_left (norm_le_insert' (Ad V F') F) (sq_nonneg a)
  have h4 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (norm_nonneg (Ad V F' - F)) hw) (sq_nonneg a)
  linarith only [h1, h2, h3, h4]

/-- The Hölder quotients in (E4) cost a relative `4 ε`. -/
private theorem fieldChange_holder (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hj : j ≤ S.k) (hβ : 0 ≤ βd) (hβ' : βd ≤ 1)
    (hx : InLayer S Ω j i x) (hxX : x ∈ fineSet S X)
    {x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} {O : Finset (Fin 4 → ℤ)}
    (hO : O.Nonempty) (hz : 0 ∈ O) (hbox : pairBox S O hO x x' ⊆ X)
    (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ i) (hγ : IsShortest x x' γ)
    {F F' : Matrix (Fin N) (Fin N) ℂ} {B : ℝ}
    (h1 : sp S.L S.k i ^ 2 * ‖F‖ ≤ B)
    (h2 : sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) *
      ‖Ad (U.hol γ) F' - F‖) ≤ B) :
    sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) *
      ‖Ad (U'.hol γ) F' - F‖) ≤ (1 + 4 * ε i x) * B := by
  let t := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i
  have hL : 0 < (S.L : ℝ) ^ i := pow_pos (by exact_mod_cast S.Lpos) _
  have ht : 0 < t := div_pos (by exact_mod_cast Transports.d1_pos hne) hL
  have ht1 : t ≤ 1 := (div_le_one hL).2 (by exact_mod_cast hd)
  have hw' : t ^ (-βd) * t ≤ 1 := by
    rw [← Real.rpow_add_one ht.ne']
    exact Real.rpow_le_one ht.le ht1 (by linarith only [hβ'])
  have ha := sq_nonneg (sp S.L S.k i)
  have hB := (mul_nonneg ha (norm_nonneg _)).trans h1
  have hε := (hs.small i x hx hxX).1
  have mem (V : Cfg) (hv : ∀ μ x, V μ x ∈ G.carrier) : V.hol γ ∈ G.carrier :=
    WalkFamilies.hol_mem_G G fun b _ ↦ WalkFamilies.val_mem_G G hv b
  have hF := fieldChange_far (mem U hU) hβ ht ht1 h1 h2
  have htr : sp S.L S.k i ^ 2 * ‖Ad (U.hol γ) F' - Ad (U'.hol γ) F'‖ ≤
      4 * t * ε i x * B := by
    rw [norm_sub_rev]
    have hh := hs.hol_sub_le hU hU' he hmove hj hx hxX hO hz hbox hd hγ
    have h3 := norm_Ad_sub_Ad_le (G.unitary _ (mem U' hU')) (G.unitary _ (mem U hU)) F'
    refine (mul_le_mul_of_nonneg_left h3 ha).trans ?_
    calc
      _ = 2 * ‖(U'.hol γ : Mat) - (U.hol γ : Mat)‖ * (sp S.L S.k i ^ 2 * ‖F'‖) := by ring
      _ ≤ 2 * (t * ε i x) * (2 * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) hF (by positivity) (by positivity)
      _ = _ := by ring
  have hw0 := Real.rpow_nonneg ht.le (-βd)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (Ad (U'.hol γ) F') (Ad (U.hol γ) F') F
  rw [norm_sub_rev (Ad (U'.hol γ) F') (Ad (U.hol γ) F')] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hw0)
  have h5 := mul_le_mul_of_nonneg_left htr hw0
  have h6 := mul_le_mul_of_nonneg_right hw' (mul_nonneg hε hB)
  linarith only [h2, h4, h5, h6]

omit [NeZero N] in
private theorem fieldChange_neighbour (hU : ∀ μ x, U μ x ∈ G.carrier) (hβ : 0 ≤ βd)
    (b : Bond (SequenceAverages.N0 S)) (hb : b.site = x) (hne : x ≠ b.plus)
    {F F' : Matrix (Fin N) (Fin N) ℂ} {B : ℝ}
    (h1 : sp S.L S.k i ^ 2 * ‖F‖ ≤ B)
    (h2 : Blocks.d1 x b.plus ≤ S.L ^ i → IsShortest x b.plus [b] →
      sp S.L S.k i ^ 2 * (((Blocks.d1 x b.plus : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) *
        ‖Ad (U.hol [b]) F' - F‖) ≤ B) :
    sp S.L S.k i ^ 2 * ‖F'‖ ≤ 2 * B := by
  have hd : Blocks.d1 x b.plus = 1 :=
    le_antisymm (by rw [← hb]; exact d1_plus b) (Transports.d1_pos hne)
  have hd' : Blocks.d1 x b.plus ≤ S.L ^ i := hd.trans_le (Nat.one_le_pow _ _ S.Lpos)
  have hγ : IsShortest x b.plus [b] := ⟨⟨hb, trivial⟩, rfl, hd.symm⟩
  have hL : 0 < (S.L : ℝ) ^ i := pow_pos (by exact_mod_cast S.Lpos) _
  have ht : 0 < (Blocks.d1 x b.plus : ℝ) / (S.L : ℝ) ^ i :=
    div_pos (by exact_mod_cast Transports.d1_pos hne) hL
  have ht1 : (Blocks.d1 x b.plus : ℝ) / (S.L : ℝ) ^ i ≤ 1 :=
    (div_le_one hL).2 (by exact_mod_cast hd')
  have hv : U.hol [b] ∈ G.carrier := WalkFamilies.hol_mem_G G fun t _ ↦ WalkFamilies.val_mem_G G hU t
  exact fieldChange_far hv hβ ht ht1 h1 (h2 hd' hγ)

omit [NeZero N] in
private theorem fieldChange_Dfw_sub {n : ℕ} {η : ℝ} (hη : 0 < η)
    {U U' : Config N n} {x : Site n} (hU : U μ x ∈ G.carrier)
    {E : Matrix (Fin N) (Fin N) ℂ} (he : E ∈ G.lie)
    (hu : U' μ x = expU ((Complex.I * (η : ℂ)) • E) * U μ x) (F : Form0 N n) :
    ‖Dfw (η : ℂ) U' μ F x - Dfw (η : ℂ) U μ F x‖ ≤ 2 * ‖E‖ * ‖F (x + unit _ μ)‖ := by
  have hsa : IsSelfAdjoint ((η : ℂ) • E) := (G.smul_mem_lie he η).1
  have hh := norm_Ad_expU_sub_le hsa (Ad (U μ x) (F (x + unit _ μ)))
  rw [norm_real_smul hη.le, G.opNorm_Ad hU] at hh
  rw [Dfw, Dfw, ← smul_sub, sub_sub_sub_cancel_right, hu, mul_smul, Ad_mul,
    norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
  exact (mul_le_mul_of_nonneg_left hh (inv_pos.2 hη).le).trans_eq (by field_simp)

omit [NeZero N] in
/-- **The change of divergence in (E4)** of Core `def:evaluation-pairs`.
Only the neighbouring bonds and plaquettes enter. Taking `a = 1` gives
the unscaled estimate `8 sup ‖𝔢‖ sup ‖K‖`. -/
theorem fieldChange_Ds2_le (hU : ∀ μ x, U μ x ∈ G.carrier)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hb : IsInteriorBond S (fineSet S X) μ x) {a δ B : ℝ} (ha : 0 < a)
    (hE : ∀ ν, ν ≠ μ → a * ‖𝔢 ν (x - unit _ ν)‖ ≤ δ)
    (hK : ∀ ν, ν ≠ μ → a ^ 2 * ‖K ν μ (x - unit _ ν)‖ ≤ B) :
    a ^ 3 * ‖Ds2 (aC S) U K μ x - Ds2 (aC S) U' K μ x‖ ≤ 8 * δ * B := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 4, κ ≠ μ := exists_ne μ
  have hd := (mul_nonneg ha.le (norm_nonneg _)).trans (hE κ hκ)
  have hB := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (hK κ hκ)
  have hη := a0_pos S
  let f := fun (V : Cfg) (ν : Fin 4) ↦ if ν ≠ μ then Dbw (aC S) V ν (K ν μ) x else 0
  have hterm (ν : Fin 4) : a ^ 3 * ‖f U ν - f U' ν‖ ≤ 2 * δ * B := by
    dsimp only [f]
    split_ifs with hν
    · let y := x - unit _ ν
      have hy : y ∈ bondsOf (fineSet S X) ν := ⟨(hb.2 ν hν).2.1, by
        unfold y; rw [sub_add_cancel]; exact hb.1.1⟩
      have hsa : IsSelfAdjoint (aC S • -𝔢 ν y) :=
        (G.smul_mem_lie (G.neg_mem_lie (he ν y hy)) (a0 S)).1
      have hh := norm_Ad_expU_sub_le hsa (K ν μ y)
      rw [norm_real_smul hη.le, norm_neg] at hh
      have hv : U'.val ⟨x, ν, false⟩ =
          (U ν y)⁻¹ * expU (Complex.I • (aC S • -𝔢 ν y)) := by
        change (U' ν y)⁻¹ = _
        rw [hmove ν y hy, expMul, mul_inv_rev, mul_smul, smul_neg, smul_neg, expU_neg]
      have h0 : U.val ⟨x, ν, false⟩ = (U ν y)⁻¹ := rfl
      rw [norm_sub_rev, Dbw, Dbw, ← smul_sub, sub_sub_sub_cancel_right, hv, h0,
        Ad_mul, ← Ad_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le,
        G.opNorm_Ad (G.carrier.inv_mem (hU ν y))]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (inv_pos.2 hη).le)
        (pow_pos ha 3).le).trans ?_
      have ht := mul_le_mul (hE ν hν) (hK ν hν) (by positivity) hd
      calc
        _ = 2 * ((a * ‖𝔢 ν y‖) * (a ^ 2 * ‖K ν μ y‖)) := by field_simp
        _ ≤ _ := by rw [mul_assoc (2 : ℝ) δ]; exact mul_le_mul_of_nonneg_left ht (by norm_num)
    · rw [sub_zero, norm_zero, mul_zero]
      positivity
  change a ^ 3 * ‖(∑ ν, f U ν) - ∑ ν, f U' ν‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_pos ha 3).le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun ν _ ↦ hterm ν).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

omit [NeZero N] in
/-- **The change of the remainder in (E4)** of Core `def:evaluation-pairs`.
For each neighbouring value the old Hölder quotient is based at `x`, even
when the neighbour lies in another layer. -/
theorem ExplicitConditions.changedThirdForm_le
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    {r : ℕ} (hX : IsCubeUnion S (((2 * r + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    (hβ : 0 ≤ βd)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hx : InLayer S Ω j i x) (hb : IsInteriorBond S (fineSet S X) μ x) :
    sp S.L S.k i ^ 3 * ‖changedThirdForm S U U' K ψ p μ x‖ ≤
      (1 + 20 * ε i x) * (d i * (ρ₀ i / CJ)) := by
  have ha := Lattices.sp_pos (k := S.k) S.Lpos i
  have hp := h.p_sup i x hx μ hb
  have hn : 1 < SequenceAverages.N0 S := by omega
  have hE (ν : Fin 4) (hν : ν ≠ μ) : sp S.L S.k i * ‖𝔢 ν (x - unit _ ν)‖ ≤ ε i x :=
    hs.near i x hx hb.1.1 ν _ ⟨(hb.2 ν hν).2.1, by rw [sub_add_cancel]; exact hb.1.1⟩
      ((WalkFamilies.dist_ef_sub_unit x ν).trans (WalkFamilies.a0_le_sp i))
  have hK (ν : Fin 4) (hν : ν ≠ μ) :
      sp S.L S.k i ^ 2 * ‖K ν μ (x - unit _ ν)‖ ≤ 2 * (d i * (ρ₀ i / CJ)) := by
    have hbox := pairBox_plaq_sub hX hN hν (hb.2 ν hν).1 (hb.2 ν hν).2
    have hne : x ≠ x - unit _ ν := fun e ↦ add_unit_ne hn (x - unit _ ν) ν (by rwa [sub_add_cancel])
    exact fieldChange_neighbour h.real_mem hβ ⟨x, ν, false⟩ rfl hne
      (h.K_sup i x hx ν μ hν (plaqIn_swap (hb.2 ν hν).1)) (h.K_holder i x hx ν μ _ _ hν hbox hne)
  have hsum := fieldChange_Ds2_le h.real_mem he hmove hb ha hE hK
  have hψ : sp S.L S.k i ^ 3 * ‖D0 (aC S) U ψ μ x - D0 (aC S) U' ψ μ x‖ ≤
      4 * ε i x * (d i * (ρ₀ i / CJ)) := by
    have hne := (add_unit_ne hn x μ).symm
    have hbox := pairBox_bond_sub hX hN hb.1
    have hfar := fieldChange_neighbour h.real_mem hβ ⟨x, μ, true⟩ rfl hne (F' := ψ (x + unit _ μ))
      (h.ψ_sup i x hx hb.1.1) (h.ψ_holder i x hx _ _ hbox hne)
    have h1 := mul_le_mul (fieldChange_here hs hx hb.1) hfar (by positivity) (hs.small i x hx hb.1.1).1
    have h2 := fieldChange_Dfw_sub (a0_pos S) (h.real_mem μ x) (he μ x hb.1) (U' := U')
      (hmove μ x hb.1) ψ
    rw [norm_sub_rev, D0, D0]
    refine (mul_le_mul_of_nonneg_left h2 (pow_pos ha 3).le).trans ?_
    linarith only [h1]
  unfold changedThirdForm
  refine (mul_le_mul_of_nonneg_left norm_add₃_le (pow_pos ha 3).le).trans ?_
  linarith only [hp, hsum, hψ]

/-- **The change of plaquette in (E1)** of Core `def:evaluation-pairs`, by
`cor:moved-plaquette` with a real initial configuration. -/
theorem FieldChangeSize.plaq_sub_le (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hx : InLayer S Ω j i x) (hp : PlaqIn (fineSet S X) μ ν x)
    {α : ℝ} (hα : Real.sqrt N * α ≤ 1 / 512)
    (hpl : CoreLean.hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (a0 S / sp S.L S.k i) ^ 2) :
    CoreLean.hs ((plaq U' μ ν x : Matrix (Fin N) (Fin N) ℂ) - (plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ)) ≤
      10 * ε i x * (a0 S / sp S.L S.k i) ^ 2 := by
  have hε := hs.small i x hx hp.1
  have hα0 : 0 ≤ α := nonneg_of_mul_nonneg_left ((hs_nonneg _).trans hpl)
    (pow_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos i)) 2)
  have had (κ : Fin 4) (Z : Mat) : ‖Ad (U κ x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad (hU κ x)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have h2 : ε i x ≤ 2 * ε i x := le_mul_of_one_le_left hε.1 (by norm_num)
  have h := MovedPlaquette.moved_plaquette_cfg (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) U 𝔢 μ ν x
    (a0_pos S) (WalkFamilies.a0_le_sp i) hα0 hε.1 (had μ) (had ν) hpl
    (fieldChange_here hs hx ⟨hp.1, hp.2.1⟩) (fieldChange_next hs hx hp)
    (fieldChange_next hs hx (plaqIn_swap hp)) (fieldChange_here hs hx ⟨hp.1, hp.2.2.1⟩)
    ((hs.grad i x hx μ ν hp).trans h2) ((hs.grad i x hx ν μ (plaqIn_swap hp)).trans h2)
    hα (hε.2.trans (by norm_num))
  rw [plaq_congr_in hmove hp, expMul_ofReal]
  exact h.1.trans h.2

/-! ### The logarithm and its first differences -/

omit [NeZero N] in
private theorem fieldChange_sup {n : ℕ} {a η r δ : ℝ} (hη : 0 < η) (ha : η ≤ a)
    {A E : Form1 N n} {x : Site n} (hA : a * ‖A ν x‖ ≤ r) (hE : a * ‖E ν x‖ ≤ δ)
    (hr : r ≤ 1 / 64) (hδ : δ ≤ 1 / 1024) :
    a * ‖movedForm η A E ν x‖ ≤ r + 2 * δ := by
  have ha0 := hη.trans_le ha
  have h1 := ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hA).trans hr
  have h2 := ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hE).trans hδ
  have h := norm_movedForm_sub_sub_le hη A E (h1.trans (by norm_num)) (h2.trans (by norm_num))
  have h3 : 64 * η * ‖E ν x‖ * ‖A ν x‖ ≤ ‖E ν x‖ := by
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [h1])
  have h4 := norm_le_insert' (movedForm η A E ν x - E ν x) (A ν x)
  have h5 := norm_le_insert' (movedForm η A E ν x) (E ν x)
  have h6 : ‖movedForm η A E ν x‖ ≤ ‖A ν x‖ + 2 * ‖E ν x‖ :=
    by linarith only [h.trans h3, h4, h5]
  exact (mul_le_mul_of_nonneg_left h6 ha0.le).trans (by linarith only [hA, hE])

/-- First take the covariant difference in the old field, using the quadratic
remainder in Core `lem:product`. -/
private theorem fieldChange_product_grad {n : ℕ} {a η r δ : ℝ} (hη : 0 < η) (ha : η ≤ a)
    {U : Config N n} {A E : Form1 N n} {x : Site n} (hU : U μ x ∈ G.carrier)
    (hA : a * ‖A ν x‖ ≤ r) (hA' : η * ‖A ν (x + unit _ μ)‖ ≤ 1 / 32)
    (hE : a * ‖E ν x‖ ≤ δ) (hE' : a * ‖E ν (x + unit _ μ)‖ ≤ δ)
    (hDA : a ^ 2 * ‖Dfw (η : ℂ) U μ (A ν) x‖ ≤ r)
    (hDE : a ^ 2 * ‖Dfw (η : ℂ) U μ (E ν) x‖ ≤ δ)
    (hr : r ≤ 1 / 64) (hδ : δ ≤ 1 / 1024) :
    a ^ 2 * ‖Dfw (η : ℂ) U μ (movedForm η A E ν) x‖ ≤ r + 9 * δ := by
  have h1 := ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hA).trans hr
  have h2 := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hE
  have h3 := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hE'
  have hd := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans hDE
  have h := norm_Dfw_movedForm_sub_sub_le hη hU (h1.trans (by norm_num)) hA'
    (h2.trans (hδ.trans (by norm_num))) (h3.trans (hδ.trans (by norm_num)))
  have h4 := mul_le_mul h3 (hDA.trans hr) (by positivity) hd
  have h5 := mul_le_mul h1 hDE (by positivity) (by norm_num)
  have h6 := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  have h7 := mul_le_mul_of_nonneg_left (norm_le_insert'
    (Dfw (η : ℂ) U μ (movedForm η A E ν) x - Dfw (η : ℂ) U μ (E ν) x)
    (Dfw (η : ℂ) U μ (A ν) x)) (sq_nonneg a)
  have h8 := mul_le_mul_of_nonneg_left (norm_le_insert'
    (Dfw (η : ℂ) U μ (movedForm η A E ν) x) (Dfw (η : ℂ) U μ (E ν) x)) (sq_nonneg a)
  linarith only [h4, h5, h6, h7, h8, hDA, hDE]

omit [NeZero N] in
/-- With the form fixed, only the transport in the forward difference changes.
The old difference controls its value at the other end of the bond. -/
private theorem fieldChange_Dfw {n : ℕ} {a η : ℝ} (hη : 0 < η) (ha : η ≤ a)
    {U U' : Config N n} {x : Site n} (hU : U μ x ∈ G.carrier)
    {E : Matrix (Fin N) (Fin N) ℂ} (he : E ∈ G.lie)
    (hu : U' μ x = expU ((Complex.I * (η : ℂ)) • E) * U μ x)
    {F : Form0 N n} (hF : a * ‖F x‖ ≤ 1 / 4)
    (hD : a ^ 2 * ‖Dfw (η : ℂ) U μ F x‖ ≤ 1 / 4) :
    a ^ 2 * ‖Dfw (η : ℂ) U' μ F x‖ ≤ a ^ 2 * ‖Dfw (η : ℂ) U μ F x‖ + a * ‖E‖ := by
  have ha0 := hη.trans_le ha
  let Z := Ad (U μ x) (F (x + unit _ μ))
  have hZ : a * ‖Z‖ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (norm_le_insert' Z (F x)) ha0.le
    have e : Z - F x = (η : ℂ) • Dfw (η : ℂ) U μ F x :=
      Ad_sub_eq_smul_Dfw hη.ne' U F μ x
    rw [e, norm_real_smul hη.le] at h
    have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha
      (norm_nonneg (Dfw (η : ℂ) U μ F x))) ha0.le
    linarith only [h, ht, hF, hD]
  have hdiff := fieldChange_Dfw_sub hη hU he hu F
  rw [← G.opNorm_Ad hU (F (x + unit _ μ))] at hdiff
  have h1 := norm_le_insert' (Dfw (η : ℂ) U' μ F x) (Dfw (η : ℂ) U μ F x)
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl hdiff)) (sq_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left hZ (mul_nonneg ha0.le (norm_nonneg E))
  linarith only [h2, h3]

omit [NeZero N] in
private theorem fieldChange_small (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hΩ : Ω 0 = Set.univ) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε) (hb : x ∈ bondsOf (fineSet S X) μ) :
    a0 S * ‖A μ x‖ ≤ 1 / 32 ∧ a0 S * ‖(-𝔢) μ x‖ ≤ 1 / 32 := by
  obtain ⟨l, hl, -⟩ := exists_inLayer hΩ j x
  have ha := WalkFamilies.a0_le_sp (S := S) l
  constructor
  · exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((h.form_sup l x hl μ hb).trans ((hρ₁ l hl.le).trans (by norm_num)))
  · simp only [Pi.neg_apply, norm_neg]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((fieldChange_here hs hl hb).trans ((hs.small l x hl hb.1).2.trans (by norm_num)))

/-- **The logarithm over the new field**, Core `def:evaluation-pairs`, (E3).
The change of base acts on the right of the exponential. -/
theorem ExplicitConditions.changeField_product
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hG : G.LieInput) (hΩ : Ω 0 = Set.univ) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε) (hb : x ∈ bondsOf (fineSet S X) μ) :
    expU ((Complex.I * aC S) • movedForm (a0 S) A (-𝔢) μ x) =
      expU ((Complex.I * aC S) • A μ x) * (expU ((Complex.I * aC S) • 𝔢 μ x))⁻¹ ∧
      movedForm (a0 S) A (-𝔢) μ x ∈ G.lieC := by
  obtain ⟨hA, hE⟩ := fieldChange_small h hΩ hρ₁ hs hb
  have hh := RetainedSmallField.psi_bond hG (a0_pos S) hA hE (h.form_mem μ x hb)
    (G.lie_subset_lieC (G.neg_mem_lie (he μ x hb)))
  refine ⟨?_, hh.2.1⟩
  simpa only [Pi.neg_apply, smul_neg, RetainedSmallField.expU_neg, movedForm_apply] using hh.1

/-- **The gradient in the new field**, Core `def:evaluation-pairs`, (E3).
The product costs `9 ε` in the old gradient and the new transport costs `ε`. -/
theorem ExplicitConditions.changeField_grad_le
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hΩ : Ω 0 = Set.univ) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε) (hx : InLayer S Ω j i x)
    (hp : PlaqIn (fineSet S X) μ ν x) :
    sp S.L S.k i ^ 2 * ‖gradU (aC S) U' (movedForm (a0 S) A (-𝔢)) (μ, ν) x‖ ≤
      d i * ρ₁ i + 10 * ε i x := by
  have ha := WalkFamilies.a0_le_sp (S := S) i
  have hb : x ∈ bondsOf (fineSet S X) ν := ⟨hp.1, hp.2.2.1⟩
  have hbμ : x ∈ bondsOf (fineSet S X) μ := ⟨hp.1, hp.2.1⟩
  have hb' : x + unit _ μ ∈ bondsOf (fineSet S X) ν := ⟨hp.2.1, hp.2.2.2⟩
  have hA := h.form_sup i x hx ν hb
  have hA' := (fieldChange_small h hΩ hρ₁ hs hb').1
  have hE : sp S.L S.k i * ‖(-𝔢) ν x‖ ≤ ε i x := by
    simpa only [Pi.neg_apply, norm_neg] using fieldChange_here hs hx hb
  have hE' : sp S.L S.k i * ‖(-𝔢) ν (x + unit _ μ)‖ ≤ ε i x := by
    simpa only [Pi.neg_apply, norm_neg] using fieldChange_next hs hx hp
  have hDE : sp S.L S.k i ^ 2 * ‖Dfw (aC S) U μ ((-𝔢) ν) x‖ ≤ ε i x := by
    have e : Dfw (aC S) U μ ((-𝔢) ν) x = -Dfw (aC S) U μ (𝔢 ν) x := by
      simp only [Dfw, Pi.neg_apply, Ad_neg, neg_sub_neg, ← smul_neg, neg_sub]
    rw [e, norm_neg]
    exact hs.grad i x hx μ ν hp
  have hr := hρ₁ i hx.le
  have hδ := (hs.small i x hx hp.1).2
  have h1 := fieldChange_sup (a0_pos S) ha hA hE hr hδ
  have h2 := fieldChange_product_grad (a0_pos S) ha (h.real_mem μ x) hA hA' hE hE'
    (h.form_grad i x hx μ ν hp) hDE hr hδ
  have h3 := fieldChange_Dfw (a0_pos S) ha (h.real_mem μ x) (he μ x hbμ) (U' := U') (U := U) (μ := μ) (x := x)
    (hmove μ x hbμ) (h1.trans (by linarith only [hr, hδ])) (h2.trans (by linarith only [hr, hδ]))
  exact h3.trans (by linarith only [h2, fieldChange_here hs hx hbμ])

/-- **Change of gauge field with prescribed new bounds** in Core
`def:evaluation-pairs`. Each product of a factor and a radius needs an
allowance of `10 ε(i,x)`. Indeed `20 ε dᵢ ρ₀ᵢ ≤ 10 ε` by plaquette smallness. -/
theorem ExplicitConditions.changeField_of_le (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    {r : ℕ} (hX : IsCubeUnion S (((2 * r + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    (hβ : 0 ≤ βd) (hβ' : βd ≤ 1) (hΩ : Ω 0 = Set.univ) (hj : j ≤ S.k)
    (hρ₀ : ∀ i ≤ j, Real.sqrt (N : ℝ) * (d i * ρ₀ i) ≤ 1 / 512) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hCJ : 0 < CJ)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    {d' ρ₀' ρ₁' : ℕ → ℝ}
    (hm : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X →
      d i * ρ₀ i + 10 * ε i x ≤ d' i * ρ₀' i ∧
      d i * ρ₁ i + 10 * ε i x ≤ d' i * ρ₁' i) :
    ExplicitConditions S G βd Ω j X d' ρ₀' ρ₁' CJ W J U'
      (movedForm (a0 S) A (-𝔢)) K ψ (changedThirdForm S U U' K ψ p) := by
  have hfin {l : ℕ} {y : Fine} (hy : InLayer S Ω j l y) (hyX : y ∈ fineSet S X)
      {T c : ℝ} (hc : c ≤ 20)
      (ht : T ≤ (1 + c * ε l y) * (d l * (ρ₀ l / CJ))) (hB : 0 ≤ d l * (ρ₀ l / CJ)) :
      T ≤ d' l * (ρ₀' l / CJ) := by
    have hε := (hs.small l y hy hyX).1
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hε) hB
    have h0 : 0 ≤ d l * ρ₀ l := by
      rw [← mul_div_assoc] at hB
      exact nonneg_of_mul_nonneg_left (by rwa [← div_eq_mul_inv]) (inv_pos.2 hCJ)
    have hN1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    have hsmall : d l * ρ₀ l ≤ 1 / 2 :=
      (le_mul_of_one_le_left h0 hN1).trans ((hρ₀ l hy.le).trans (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left hsmall hε
    refine ht.trans ((show (1 + c * ε l y) * (d l * (ρ₀ l / CJ)) ≤
      (1 + 20 * ε l y) * (d l * (ρ₀ l / CJ)) by linarith only [h1]).trans ?_)
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [h2, (hm l y hy hyX).1]) hCJ.le
  have hsup (l : ℕ) (y : Fine) (hy : InLayer S Ω j l y) (hyX : y ∈ fineSet S X) :
      d l * (ρ₀ l / CJ) ≤ d' l * (ρ₀' l / CJ) := by
    have hB := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (h.ψ_sup l y hy hyX)
    exact hfin hy hyX (c := 0) (by norm_num) (by simp) hB
  have hu : ∀ μ x, U μ x ∈ G.complexified := fun μ x ↦ hComplex (h.real_mem μ x)
  have hu' : ∀ μ x, U' μ x ∈ G.complexified := fun μ x ↦ hComplex (hU' μ x)
  refine
    { rep := fun μ x hb ↦ ?_
      real_mem := hU'
      pair_mem := h.pair_mem
      form_mem := fun μ x hb ↦ (h.changeField_product hG hΩ hρ₁ he hs hb).2
      plaq_real := fun i x hx μ ν hne hp ↦ ?_
      plaq_pair := fun i x hx μ ν hne hp ↦ ?_
      form_sup := fun i x hx μ hb ↦ ?_
      form_grad := fun i x hx μ ν hp ↦ ?_
      K_mem := h.K_mem
      ψ_mem := h.ψ_mem
      p_mem := fun μ x hb ↦ ?_
      K_skew := h.K_skew
      second := fun μ x hb ↦ by rw [h.second μ x hb, changedThirdForm]; abel
      K_sup := fun i x hx μ ν hne hp ↦ (h.K_sup i x hx μ ν hne hp).trans (hsup i x hx hp.1)
      K_holder := fun i x hx μ ν x' γ hne hbox hxx hd hγ ↦ ?_
      ψ_sup := fun i x hx hy ↦ (h.ψ_sup i x hx hy).trans (hsup i x hx hy)
      ψ_holder := fun i x hx x' γ hbox hxx hd hγ ↦ ?_
      p_sup := fun i x hx μ hb ↦ ?_ }
  · rw [h.rep μ x hb, (h.changeField_product hG hΩ hρ₁ he hs hb).1, hmove μ x hb,
      expMul, mul_assoc, inv_mul_cancel_left]
  · have hpl := h.plaq_real i x hx μ ν hne hp
    have hd := hs.plaq_sub_le h.real_mem hmove hx hp (hρ₀ i hx.le) hpl
    have h1 := hs_add_le ((plaq U' μ ν x : Mat) - (plaq U μ ν x : Mat)) ((plaq U μ ν x : Mat) - 1)
    rw [sub_add_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_right (hm i x hx hp.1).1 (sq_nonneg (a0 S / sp S.L S.k i))
    linarith only [h1, hd, hpl, h2]
  · refine (h.plaq_pair i x hx μ ν hne hp).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith only [(hs.small i x hx hp.1).1, (hm i x hx hp.1).1]
  · have hE : sp S.L S.k i * ‖(-𝔢) μ x‖ ≤ ε i x := by
      simpa only [Pi.neg_apply, norm_neg] using fieldChange_here hs hx hb
    refine (fieldChange_sup (a0_pos S) (WalkFamilies.a0_le_sp i) (h.form_sup i x hx μ hb)
      hE (hρ₁ i hx.le) (hs.small i x hx hb.1).2).trans ?_
    linarith only [(hs.small i x hx hb.1).1, (hm i x hx hb.1).2]
  · refine (h.changeField_grad_le hΩ hρ₁ he hmove hs hx hp).trans ?_
    exact (hm i x hx hp.1).2
  · have hK := fun ν (hn : ν ≠ μ) ↦ And.intro
      (h.K_mem ν μ x hn (plaqIn_swap (hb.2 ν hn).1))
      (h.K_mem ν μ _ hn (plaqIn_swap (hb.2 ν hn).2))
    have hψ := h.ψ_mem x hb.1.1
    have hψ' := h.ψ_mem _ hb.1.2
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (h.p_mem μ x hb)
      ((G.lieCSubmodule hG).sub_mem (Ds2_mem_at hG _ hu hK) (Ds2_mem_at hG _ hu' hK)))
      ((G.lieCSubmodule hG).sub_mem (D0_mem_at hG _ hu hψ hψ') (D0_mem_at hG _ hu' hψ hψ'))
  · have hp := (RetainedSmallField.plaqIn_of_box hbox
      (by have := fourD1_lt S (hx.le.trans hj) hd; omega)).1
    have h1 := h.K_sup i x hx μ ν hne hp
    have h2 := h.K_holder i x hx μ ν x' γ hne hbox hxx hd hγ
    exact hfin hx hp.1 (c := 4) (by norm_num)
      (fieldChange_holder hs h.real_mem hU' he hmove hj hβ hβ' hx hp.1
        (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) hbox hxx hd hγ h1 h2)
      ((mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans h1)
  · have hy := (RetainedSmallField.sites_of_box hbox
      (by have := fourD1_lt S (hx.le.trans hj) hd; omega)).1
    have h1 := h.ψ_sup i x hx hy
    have h2 := h.ψ_holder i x hx x' γ hbox hxx hd hγ
    exact hfin hx hy (c := 4) (by norm_num)
      (fieldChange_holder hs h.real_mem hU' he hmove hj hβ hβ' hx hy
        siteOffsets_nonempty (by simp [siteOffsets]) hbox hxx hd hγ h1 h2)
      ((mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans h1)
  · exact hfin hx hb.1.1 le_rfl
      (h.changedThirdForm_le hX hN hβ he hmove hs hx hb)
      ((mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (h.ψ_sup i x hx hb.1.1))

/-- **Change of gauge field in (E1), (E3), (E4)** of Core `def:evaluation-pairs`.
The increase of the layer factor is at most `10 mᵢ` when `mᵢ` bounds the local
errors in units of both radii. -/
theorem ExplicitConditions.changeField (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    {r : ℕ} (hX : IsCubeUnion S (((2 * r + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    (hβ : 0 ≤ βd) (hβ' : βd ≤ 1) (hΩ : Ω 0 = Set.univ) (hj : j ≤ S.k)
    (hρ₀ : ∀ i ≤ j, Real.sqrt (N : ℝ) * (d i * ρ₀ i) ≤ 1 / 512) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hCJ : 0 < CJ)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hm : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X →
      ε i x ≤ m i * ρ₀ i ∧ ε i x ≤ m i * ρ₁ i) :
    ExplicitConditions S G βd Ω j X (fun i ↦ d i + 10 * m i) ρ₀ ρ₁ CJ W J U'
      (movedForm (a0 S) A (-𝔢)) K ψ (changedThirdForm S U U' K ψ p) := by
  refine h.changeField_of_le hG hComplex hX hN hβ hβ' hΩ hj hρ₀ hρ₁ hCJ he hU' hmove hs ?_
  intro i x hx hy
  constructor
  · linarith only [(hm i x hx hy).1]
  · linarith only [(hm i x hx hy).2]

/-- **Absolute errors in the two radii**, Core `def:evaluation-pairs`. -/
theorem ExplicitConditions.changeField_radii (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    {r : ℕ} (hX : IsCubeUnion S (((2 * r + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    (hβ : 0 ≤ βd) (hβ' : βd ≤ 1) (hΩ : Ω 0 = Set.univ) (hj : j ≤ S.k)
    (hρ₀ : ∀ i ≤ j, Real.sqrt (N : ℝ) * (d i * ρ₀ i) ≤ 1 / 512) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hCJ : 0 < CJ)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    (hmove : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = expMul (aC S) 𝔢 U μ x)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hm : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X → ε i x ≤ m i) :
    ExplicitConditions S G βd Ω j X (fun _ ↦ 1) (fun i ↦ d i * ρ₀ i + 10 * m i)
      (fun i ↦ d i * ρ₁ i + 10 * m i) CJ W J U'
      (movedForm (a0 S) A (-𝔢)) K ψ (changedThirdForm S U U' K ψ p) := by
  refine h.changeField_of_le hG hComplex hX hN hβ hβ' hΩ hj hρ₀ hρ₁ hCJ he hU' hmove hs ?_
  intro i x hx hy
  constructor <;> linarith only [hm i x hx hy]

/-- **Change of field followed by a real gauge transformation**, Core
`def:evaluation-pairs` and `prop:third-pair`. -/
theorem ExplicitConditions.changeField_gauge (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    {r : ℕ} (hX : IsCubeUnion S (((2 * r + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    (hβ : 0 ≤ βd) (hβ' : βd ≤ 1) (hΩ : Ω 0 = Set.univ) (hj : j ≤ S.k)
    (hρ₀ : ∀ i ≤ j, Real.sqrt (N : ℝ) * (d i * ρ₀ i) ≤ 1 / 512) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hCJ : 0 < CJ)
    (he : ∀ μ x, 𝔢 μ x ∈ G.lie)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (hm : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X →
      ε i x ≤ m i * ρ₀ i ∧ ε i x ≤ m i * ρ₁ i)
    {w : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) :
    ExplicitConditions S G βd Ω j X (fun i ↦ d i + 10 * m i) ρ₀ ρ₁ CJ (W.gauge w) (AdF1 w J)
      ((expMul (aC S) 𝔢 U).gauge w) (AdF1 w (movedForm (a0 S) A (-𝔢))) (AdF2 w K) (AdF0 w ψ)
      (AdF1 w (changedThirdForm S U (expMul (aC S) 𝔢 U) K ψ p)) :=
  (h.changeField hG hComplex hX hN hβ hβ' hΩ hj hρ₀ hρ₁ hCJ (fun μ x _ ↦ he μ x)
    (expMul_mem_carrier (a0 S) he h.real_mem) (fun _ _ _ ↦ rfl) hs hm).gauge hComplex hw

/-! ### Families with fixed gauge fields -/

omit [NeZero N] in
/-- **Holomorphic dependence in (E3) and (E4)** of Core `def:evaluation-pairs`.
Only values on the indicated bonds, plaquettes and sites are used. The two
entries of the pair are unchanged and their dependence on the parameter is
irrelevant to these four assertions. -/
theorem ExplicitConditions.changeField_analyticAt
    {Az pz : ℂ → Forms} {Kz : ℂ → Form2 N (SequenceAverages.N0 S)}
    {ψz : ℂ → Form0 N (SequenceAverages.N0 S)} {z : ℂ}
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U (Az z) (Kz z) (ψz z) (pz z))
    (hΩ : Ω 0 = Set.univ) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε) (V : Cfg)
    (hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → AnalyticAt ℂ (fun t ↦ Az t μ x) z)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → AnalyticAt ℂ (fun t ↦ Kz t μ ν x) z)
    (hψ : ∀ x ∈ fineSet S X, AnalyticAt ℂ (fun t ↦ ψz t x) z)
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → AnalyticAt ℂ (fun t ↦ pz t μ x) z) :
    (∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      AnalyticAt ℂ (fun t ↦ movedForm (a0 S) (Az t) (-𝔢) μ x) z) ∧
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → AnalyticAt ℂ (fun t ↦ Kz t μ ν x) z) ∧
    (∀ x ∈ fineSet S X, AnalyticAt ℂ (fun t ↦ ψz t x) z) ∧
    (∀ μ x, IsInteriorBond S (fineSet S X) μ x →
      AnalyticAt ℂ (fun t ↦ changedThirdForm S U V (Kz t) (ψz t) (pz t) μ x) z) := by
  refine ⟨fun μ x hb ↦ ?_, hK, hψ, fun μ x hb ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := fieldChange_small h hΩ hρ₁ hs hb
    exact analyticAt_movedForm (a0_pos S) (A := Az) (𝔄 := fun _ ↦ -𝔢) (hA μ x hb)
      analyticAt_const (by linarith only [h1, h2, log_two_gt_eighth])
  · have hD (T : Cfg) : AnalyticAt ℂ (fun t ↦ Ds2 (aC S) T (Kz t) μ x) z := by
      unfold Ds2
      refine Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
      by_cases hν : ν ≠ μ
      · simp only [ite_eq_left hν, Dbw]
        have h1 := hK ν μ x hν (plaqIn_swap (hb.2 ν hν).1)
        have h2 := hK ν μ _ hν (plaqIn_swap (hb.2 ν hν).2)
        exact ((SFBounds.Ad_analyticAt (W := fun _ ↦ T.val ⟨x, ν, false⟩)
          analyticAt_const h2).sub h1).fun_const_smul
      · simp only [ite_eq_right hν]
        exact analyticAt_const
    have h0 (T : Cfg) : AnalyticAt ℂ (fun t ↦ D0 (aC S) T (ψz t) μ x) z :=
      ((SFBounds.Ad_analyticAt (W := fun _ ↦ T μ x) analyticAt_const
        (hψ _ hb.1.2)).sub (hψ _ hb.1.1)).fun_const_smul
    exact ((hp μ x hb).add ((hD U).sub (hD V))).add ((h0 U).sub (h0 V))

omit [NeZero N] in
/-- **Reality of the four forms** in Core `def:evaluation-pairs`, (E3), (E4).
The Lie algebra conditions on the given forms are local to `X`. -/
theorem ExplicitConditions.changeField_real
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hG : G.LieInput) (hΩ : Ω 0 = Set.univ) (hρ₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hs : FieldChangeSize S Ω j X U 𝔢 ε)
    (he : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → 𝔢 μ x ∈ G.lie)
    (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    (hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A μ x ∈ G.lie)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x ∈ G.lie)
    (hψ : ∀ x ∈ fineSet S X, ψ x ∈ G.lie)
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p μ x ∈ G.lie) :
    (∀ μ x, x ∈ bondsOf (fineSet S X) μ → movedForm (a0 S) A (-𝔢) μ x ∈ G.lie) ∧
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x ∈ G.lie) ∧
    (∀ x ∈ fineSet S X, ψ x ∈ G.lie) ∧
    (∀ μ x, IsInteriorBond S (fineSet S X) μ x → changedThirdForm S U U' K ψ p μ x ∈ G.lie) := by
  refine ⟨fun μ x hb ↦ ?_, hK, hψ, fun μ x hb ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := fieldChange_small h hΩ hρ₁ hs hb
    exact movedForm_mem_lie hG (a0_pos S) (A := A) (𝔄 := -𝔢) (hA μ x hb)
      (G.neg_mem_lie (he μ x hb)) (by linarith only [h1, h2])
  · have hsc {Z : Mat} (hz : Z ∈ G.lie) : (aC S)⁻¹ • Z ∈ G.lie := by
      rw [← Complex.ofReal_inv]
      exact G.smul_mem_lie hz _
    have hD (T : Cfg) (hT : ∀ μ x, T μ x ∈ G.carrier) : Ds2 (aC S) T K μ x ∈ G.lie := by
      unfold Ds2
      refine hG.sum_mem _ fun ν _ ↦ ?_
      split_ifs with hν
      · exact hsc (hG.sub_mem (G.Ad_mem_lie (WalkFamilies.val_mem_G G hT ⟨x, ν, false⟩)
          (hK ν μ _ hν (plaqIn_swap (hb.2 ν hν).2))) (hK ν μ x hν (plaqIn_swap (hb.2 ν hν).1)))
      · exact G.zero_mem_lie
    have h0 (T : Cfg) (hT : ∀ μ x, T μ x ∈ G.carrier) : D0 (aC S) T ψ μ x ∈ G.lie :=
      hsc (hG.sub_mem (G.Ad_mem_lie (hT μ x) (hψ _ hb.1.2)) (hψ _ hb.1.1))
    exact hG.add_mem _ (hG.add_mem _ (hp μ x hb) _ (hG.sub_mem (hD U h.real_mem) (hD U' hU')))
      _ (hG.sub_mem (h0 U h.real_mem) (h0 U' hU'))

end CoreLean.WilsonLoop

end
