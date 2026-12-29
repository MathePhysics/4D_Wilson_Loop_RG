module

public import CoreLean.SF5a
public import CoreLean.PairTerms8
public import CoreLean.LAPairBoxGeom
public import CoreLean.WilsonLoop.Core.ExplicitConditions
public import CoreLean.WilsonLoop.Core.TwistField

@[expose] public section

/-!
# The explicit conditions for the twisted pairs

`lem:membership-twist` (Core, `BALABAN_CORE.tex`): if `(𝐔, 𝐉)` satisfies the conditions (E1), (E3), (E4) with the factors `d_i ≤ 1`, and
`λ`, `a_iD_Uλ`, `a_i²∇_UD_Uλ` are at most `μ_i` near the layer `i`, then the pair `(𝐔^s, Ad_s𝐉)`, `s = e^{iλ}`, satisfies them with the
radii `(1 + 2⁹μ_i)d_iρ_{0,i}` and `d_iρ_{1,i} + 2⁹μ_i` (`explicitConditions_twist`). The part (i) of the lemma is in `TwistField.lean`.

The remainder `r` of the second entry contains the values of `K` and `ψ` at the neighbours of a site. They are bounded by the Hölder
numbers at the pair of neighbours; so the domain is a union of cubes, for which the box of two neighbours lies in the domain with the
plaquettes of the bond (`pairBox_neighbour_sub`).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete LatticePaths RetainedGauge
  Transports GridMaps PairTerms

/-! ### The box of two neighbours -/

section Neighbours

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The box of the cells at two neighbours** lies in a union of cubes which contains its sites. -/
theorem pairBox_neighbour_sub {X : Set Torus} {h : ℕ} (hX : IsCubeUnion S (((2 * h + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {J : Finset (Fin 4)} (hOJ : ∀ o ∈ O, ∀ κ, 0 ≤ o κ ∧ o κ ≤ if κ ∈ J then 1 else 0)
    {x x' : Fine} {t : Fin 4 → ℤ} (ht : ∀ κ, x' κ - x κ = ((t κ : ℤ) : ZMod (SequenceAverages.N0 S))) (ht1 : ∀ κ, -1 ≤ t κ ∧ t κ ≤ 1)
    (hc : ∀ e : Fin 4 → ℤ, (∀ κ, min 0 (t κ) ≤ e κ ∧ e κ ≤ max 0 (t κ) + if κ ∈ J then 1 else 0) → S.ef (offSite S x e) ∈ X) :
    pairBox S O hO x x' ⊆ X := by
  obtain ⟨C, hC, rfl⟩ := hX
  have hv : ∀ κ, (x' κ - x κ).valMinAbs = t κ := fun κ => by
    rw [ht κ]; exact Blocks.valMinAbs_intCast (by have := ht1 κ; omega) (by have := ht1 κ; omega)
  have hinf : ∀ κ, 0 ≤ O.inf' hO (fun o => o κ) := fun κ => Finset.le_inf' hO _ fun o ho => (hOJ o ho κ).1
  have hsup : ∀ κ, O.sup' hO (fun o => o κ) ≤ if κ ∈ J then 1 else 0 := fun κ => Finset.sup'_le hO _ fun o ho => (hOJ o ho κ).2
  have hJ1 : ∀ κ, (if κ ∈ J then (1 : ℤ) else 0) ≤ 1 := fun κ => by split_ifs <;> norm_num
  refine (pairBox_sub_iff S hC hO x x' fun κ => ?_).2 fun p hp => ?_
  · rw [hv κ]
    have h1 := ht1 κ; have h2 := hinf κ; have h3 := hsup κ; have h4 := hJ1 κ
    constructor
    · have : -1 ≤ min 0 (t κ) := le_min (by norm_num) h1.1
      omega
    · have : max 0 (t κ) ≤ 1 := max_le (by norm_num) h1.2
      omega
  · have e : p = offSite S x fun κ => (p κ - x κ).valMinAbs := funext fun κ => by
      show p κ = x κ + (((p κ - x κ).valMinAbs : ℤ) : ZMod (SequenceAverages.N0 S))
      rw [ZMod.coe_valMinAbs, add_sub_cancel]
    rw [e]
    refine hc _ fun κ => ?_
    have h1 := hp κ; have h2 := hinf κ; have h3 := hsup κ
    rw [hv κ] at h1
    exact ⟨by linarith only [h1.1, h2], by linarith only [h1.2, h3]⟩

lemma unit_eq_cast (n : ℕ) (ν κ : Fin 4) : unit n ν κ = (((if κ = ν then 1 else 0 : ℤ)) : ZMod n) := by
  unfold unit
  rcases eq_or_ne κ ν with rfl | h
  · simp
  · simp [h]

/-- **The box of `x` and `x - e_ν` with the cells of the plaquettes `(ν, μ)`** lies in `X` with the two plaquettes at these sites. -/
theorem pairBox_plaq_sub {X : Set Torus} {h : ℕ} (hX : IsCubeUnion S (((2 * h + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    {μ ν : Fin 4} (hne : ν ≠ μ) {x : Fine} (h1 : PlaqIn (fineSet S X) μ ν x) (h2 : PlaqIn (fineSet S X) μ ν (x - unit _ ν)) :
    pairBox S (squareOffsets ν μ) (squareOffsets_nonempty ν μ) x (x - unit _ ν) ⊆ X := by
  refine pairBox_neighbour_sub hX hN (squareOffsets_nonempty ν μ) (J := {ν, μ}) (fun o ho κ => ?_) (t := fun κ => if κ = ν then -1 else 0)
    (fun κ => ?_) (fun κ => by split_ifs <;> norm_num) fun e he => ?_
  · simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ho with rfl | rfl | rfl | rfl <;> simp only [Pi.zero_apply, Pi.add_apply, Pi.single_apply] <;>
      split_ifs <;> simp_all
  · rw [Pi.sub_apply, unit_eq_cast]; split_ifs <;> push_cast <;> ring
  · have ev : -1 ≤ e ν ∧ e ν ≤ 1 := by have := he ν; simp at this; omega
    have em : 0 ≤ e μ ∧ e μ ≤ 1 := by have := he μ; simp [hne.symm] at this; omega
    have eo : ∀ κ, κ ≠ ν → κ ≠ μ → e κ = 0 := fun κ hk hk' => by have := he κ; simp [hk, hk'] at this; omega
    have key : offSite S x e = x + (e ν : ZMod (SequenceAverages.N0 S)) • unit _ ν + (e μ : ZMod (SequenceAverages.N0 S)) • unit _ μ := by
      funext κ
      show x κ + ((e κ : ℤ) : ZMod _) = x κ + (e ν : ZMod _) * unit _ ν κ + (e μ : ZMod _) * unit _ μ κ
      rw [unit_eq_cast, unit_eq_cast]
      rcases eq_or_ne κ ν with rfl | hk
      · simp [hne]
      · rcases eq_or_ne κ μ with rfl | hk'
        · simp [hk]
        · simp [hk, hk', eo κ hk hk']
    rw [key]
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    have c1 : e ν = -1 ∨ e ν = 0 ∨ e ν = 1 := by omega
    have c2 : e μ = 0 ∨ e μ = 1 := by omega
    rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [c1, c2] <;>
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_smul, one_smul, zero_smul, add_zero, ← sub_eq_add_neg]
    · exact b1
    · exact b2
    · exact a1
    · exact a2
    · exact a3
    · rw [add_right_comm]; exact a4

/-- The box of the two ends of a bond of `X`. -/
theorem pairBox_bond_sub {X : Set Torus} {h : ℕ} (hX : IsCubeUnion S (((2 * h + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S)
    {μ : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) μ) : pairBox S siteOffsets siteOffsets_nonempty x (x + unit _ μ) ⊆ X := by
  refine pairBox_neighbour_sub hX hN siteOffsets_nonempty (J := ∅) (fun o ho κ => ?_) (t := fun κ => if κ = μ then 1 else 0)
    (fun κ => ?_) (fun κ => by split_ifs <;> norm_num) fun e he => ?_
  · simp only [siteOffsets, Finset.mem_singleton] at ho
    subst ho; simp
  · rw [Pi.add_apply, unit_eq_cast]; ring
  · have em : 0 ≤ e μ ∧ e μ ≤ 1 := by have := he μ; simp at this; omega
    have eo : ∀ κ, κ ≠ μ → e κ = 0 := fun κ hk => by have := he κ; simp [hk] at this; omega
    have key : offSite S x e = x + (e μ : ZMod (SequenceAverages.N0 S)) • unit _ μ := by
      funext κ
      show x κ + ((e κ : ℤ) : ZMod _) = x κ + (e μ : ZMod _) * unit _ μ κ
      rw [unit_eq_cast]
      rcases eq_or_ne κ μ with rfl | hk
      · simp
      · simp [hk, eo κ hk]
    rw [key]
    rcases (by omega : e μ = 0 ∨ e μ = 1) with c | c <;> rw [c] <;>
      simp only [Int.cast_one, Int.cast_zero, one_smul, zero_smul, add_zero]
    exacts [hx.1, hx.2]

end Neighbours

/-! ### The twisted pair -/

section Twist

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **`eq:twist-size`**: the numbers of `λ` near the layers of `X`, in the units of the layers. -/
def TwistSize (X : Set Torus) (Ω : ℕ → Set Torus) (j : ℕ) (U : Cfg) (l : Form0 N (SequenceAverages.N0 S)) (m : ℕ → ℝ) : Prop :=
  ∀ i x, InLayer S Ω j i x → ∀ z ∈ fineSet S X, dist (S.ef x) (S.ef z) ≤ sp S.L S.k i → ‖l z‖ ≤ m i ∧
    (∀ ν, z ∈ bondsOf (fineSet S X) ν → sp S.L S.k i * ‖D0 (aC S) U l ν z‖ ≤ m i) ∧
    ∀ μ ν, PlaqIn (fineSet S X) μ ν z → sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U (D0 (aC S) U l) (μ, ν) z‖ ≤ m i

/-- The third form `Ad_sp + r` of the twisted pair. -/
def twistRest (U : Cfg) (l : Form0 N (SequenceAverages.N0 S)) (J : Forms) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) : Forms := fun μ x =>
  Ad (twistGauge l x) (J μ x) - Ds2 (aC S) U (fun μ ν x => Ad (twistGauge l x) (K μ ν x)) μ x -
    D0 (aC S) U (fun x => Ad (twistGauge l x) (ψ x)) μ x

/-- **The transformation `Ad_s` and a transport**: for `V ∈ G`, `V` the transport from `x'` to `x`, with `‖Ad_Vλ(x') - λ(x)‖ ≤ ε`. -/
lemma norm_twist_comm_le {V : GLN} {X X' : Mat} {ε : ℝ} (hX : ‖X‖ ≤ 1 / 32) (hX' : ‖Ad V X'‖ ≤ 1 / 32) (h : ‖Ad V X' - X‖ ≤ ε)
    (F : Mat) : ‖Ad (expU (Complex.I • X)) (Ad V F) - Ad V (Ad (expU (Complex.I • X')) F)‖ ≤ 8 * ε * ‖Ad V F‖ := by
  have e : Ad V (Ad (expU (Complex.I • X')) F) = Ad (expU (Complex.I • Ad V X')) (Ad V F) := by
    rw [← Ad_smul, ← expU_conj, ← Ad_mul, ← Ad_mul, inv_mul_cancel_right]
  rw [e, norm_sub_rev]
  exact (norm_Ad_exp_sub_Ad_exp_le hX hX' _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (norm_nonneg _))

/-- `‖Ad_{s}F‖ ≤ (1 + 6m)‖F‖`. -/
lemma norm_Ad_twist_le {X : Mat} {m : ℝ} (hX : ‖X‖ ≤ m) (hm : m ≤ 1 / 32) (F : Mat) :
    ‖Ad (expU (Complex.I • X)) F‖ ≤ (1 + 6 * m) * ‖F‖ := by
  have h1 := norm_Ad_exp_sub_le (hX.trans hm) F
  have h2 := norm_le_insert' (Ad (expU (Complex.I • X)) F) F
  have h3 := mul_le_mul_of_nonneg_right hX (norm_nonneg F)
  linarith only [h1, h2, h3]

/-- **`lem:membership-twist`(ii)**: the twisted pair satisfies the explicit conditions, with the gauge field `U` and with the forms
`Ad_sK`, `Ad_sψ`, `Ad_sp + r`. -/
theorem explicitConditions_twist (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {X : Set Torus} {h : ℕ}
    (hX : IsCubeUnion S (((2 * h + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S) {βd : ℝ} (hβ0 : 0 ≤ βd) (hβ1 : βd ≤ 1)
    {Ω : ℕ → Set Torus} (h0 : Ω 0 = Set.univ) {j : ℕ} (hjk : j ≤ S.k) {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hd1 : ∀ i, d i ≤ 1) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hρ : ∀ i, ρ₁ i ≤ 1 / 64) (hCJ : 0 < CJ) {Ub : Cfg} {J : Forms}
    {U : Cfg} {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p) {l : Form0 N (SequenceAverages.N0 S)} (hl : ∀ x, l x ∈ G.lieC)
    {m : ℕ → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hm : ∀ i, m i ≤ 1 / 2048) (hsize : TwistSize X Ω j U l m) :
    ExplicitConditions S G βd Ω j X (fun _ => 1) (fun i => (1 + 2 ^ 9 * m i) * (d i * ρ₀ i)) (fun i => d i * ρ₁ i + 2 ^ 9 * m i) CJ
      (Ub.gauge (twistGauge l)) (fun μ x => Ad (twistGauge l x) (J μ x)) U
          (RetainedSmallField.movedForm S (twistForm Ub l) A')
      (fun μ ν x => Ad (twistGauge l x) (K μ ν x)) (fun x => Ad (twistGauge l x) (ψ x)) (twistRest U l J K ψ) := by
  have ha := a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsa : ∀ i, sp S.L S.k i = a0 S * (S.L : ℝ) ^ i := fun i => by simp only [sp, a0]; ring
  have hsu : ∀ i, a0 S ≤ sp S.L S.k i := fun i => by
    rw [hsa]; exact le_mul_of_one_le_right ha.le (one_le_pow₀ hL1)
  have hs0 : ∀ i, 0 < sp S.L S.k i := fun i => ha.trans_le (hsu i)
  have hcast : aC S ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hUg : LatticeKappa.IsGField G U := fun μ x => hq.real_mem μ x
  have hUr : ∀ μ x, U μ x ∈ G.complexified := fun μ x => hComplex (hq.real_mem μ x)
  have hsm : ∀ x, twistGauge l x ∈ G.complexified := fun x =>
    Subgroup.subset_closure ⟨_, hl x, rfl⟩
  have hinv : ∀ M : Mat, ‖(aC S)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := fun M => by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hdρ : ∀ i, 0 ≤ d i * ρ₁ i := fun i => mul_nonneg (hd0 i) (hρ₁ i)
  have hdρ' : ∀ i, d i * ρ₁ i ≤ 1 / 64 := fun i => (mul_le_of_le_one_left (hρ₁ i) (hd1 i)).trans (hρ i)
  have hm' : ∀ i, m i ≤ 1 / 128 := fun i => (hm i).trans (by norm_num)
  -- a site and its neighbours in the unit of its layer
  have hself : ∀ i (x : Fine), dist (S.ef x) (S.ef x) ≤ sp S.L S.k i := fun i x => by rw [dist_self]; exact (hs0 i).le
  have hnext : ∀ i (x : Fine) μ, dist (S.ef x) (S.ef (x + unit _ μ)) ≤ sp S.L S.k i := fun i x μ => by
    rw [dist_comm]; exact (WalkFamilies.dist_ef_add_unit x μ).trans (hsu i)
  have hat : ∀ {i x}, InLayer S Ω j i x → ∀ {ν}, x ∈ bondsOf (fineSet S X) ν → TwistSizeAt U l (sp S.L S.k i) (m i) ν x :=
    fun {i x} hx {ν} hb => ⟨(hsize i x hx x hb.1 (hself i x)).1, (hsize i x hx x hb.1 (hself i x)).2.1 ν hb⟩
  have hat' : ∀ {i x}, InLayer S Ω j i x → ∀ {μ ν}, x + unit _ μ ∈ bondsOf (fineSet S X) ν →
      TwistSizeAt U l (sp S.L S.k i) (m i) ν (x + unit _ μ) := fun {i x} hx {μ ν} hb =>
    ⟨(hsize i x hx _ hb.1 (hnext i x μ)).1, (hsize i x hx _ hb.1 (hnext i x μ)).2.1 ν hb⟩
  have hu : ∀ {i} {M : Mat} {c : ℝ}, sp S.L S.k i * ‖M‖ ≤ c → ‖aC S • M‖ ≤ a0 S / sp S.L S.k i * c := fun {i M c} h => by
    rw [norm_real_smul ha.le, div_mul_eq_mul_div, le_div_iff₀ (hs0 i)]
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  have hq1 : ∀ i, a0 S / sp S.L S.k i ≤ 1 := fun i => (div_le_one (hs0 i)).2 (hsu i)
  have hq0 : ∀ i, 0 ≤ a0 S / sp S.L S.k i := fun i => (div_pos ha (hs0 i)).le
  -- the two forms at a bond
  have hA1 : ∀ {i x}, InLayer S Ω j i x → ∀ {ν}, x ∈ bondsOf (fineSet S X) ν →
      ‖aC S • twistForm Ub l ν x‖ ≤ 9 * (a0 S / sp S.L S.k i * m i) ∧ ‖aC S • A' ν x‖ ≤ a0 S / sp S.L S.k i * (d i * ρ₁ i) :=
    fun {i x} hx {ν} hb => ⟨norm_twistForm_le (hsu i) (hdρ i) (hdρ' i) (hm0 i) (hm' i) (hq.rep ν x hb) (hq.form_sup i x hx ν hb) (hat hx hb),
      hu (hq.form_sup i x hx ν hb)⟩
  have hsmall : ∀ {i} {c e : ℝ}, 0 ≤ c → c ≤ e → a0 S / sp S.L S.k i * c ≤ e := fun {i c e} hc h =>
    (mul_le_of_le_one_left hc (hq1 i)).trans h
  have hA2 : ∀ {ν x}, x ∈ bondsOf (fineSet S X) ν → ‖aC S • twistForm Ub l ν x‖ ≤ 1 / 128 ∧ ‖aC S • A' ν x‖ ≤ 1 / 64 := fun {ν x} hb => by
    obtain ⟨i, hx, -⟩ := exists_inLayer h0 j x
    obtain ⟨h1, h2⟩ := hA1 hx hb
    exact ⟨h1.trans (by linarith only [hsmall (i := i) (hm0 i) (hm i)]), h2.trans (hsmall (hdρ i) (hdρ' i))⟩
  have hAdl : ∀ {ν x}, x ∈ bondsOf (fineSet S X) ν → ‖l x‖ ≤ 1 / 2048 ∧ ‖Ad (Ub ν x) (l (x + unit _ ν))‖ ≤ 1 / 128 := fun {ν x} hb => by
    obtain ⟨i, hx, -⟩ := exists_inLayer h0 j x
    have h1 := (hat hx hb).sup
    have h2 := norm_twist_delta_le (hdρ' i) (hq0 i) (hq1 i) (hm0 i) h1 ((hA1 hx hb).2.trans
      (by linarith only [mul_nonneg (hq0 i) (hdρ i)])) (hu (hat hx hb).der)
    rw [← twist_delta_eq l (hq.rep ν x hb), norm_sub_rev] at h2
    have h3 := norm_le_insert' (Ad (Ub ν x) (l (x + unit _ ν))) (l x)
    exact ⟨h1.trans (hm i), by linarith only [h1, h2, h3, hm i, hsmall (i := i) (hm0 i) (hm i)]⟩
  -- the transport of `λ` along a shortest path
  have hpath : ∀ {i x}, InLayer S Ω j i x → ∀ {x' : Fine} {γ} {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty), (0 : Fin 4 → ℤ) ∈ O →
      pairBox S O hO x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ i → IsShortest x x' γ →
      ‖Ad (U.hol γ) (l x') - l x‖ ≤ Blocks.d1 x x' * (a0 S / sp S.L S.k i * m i) := fun {i x} hx {x' γ O} hO hO0 hbox hd hγ => by
    have h1 := path_cov_sum (fun μ x => G.unitary _ (hq.real_mem μ x)) l
      (X := {z | z ∈ fineSet S X ∧ dist (S.ef x) (S.ef z) ≤ sp S.L S.k i}) (c := a0 S / sp S.L S.k i * m i)
      (fun μ y hy hy' => by
        rw [Ad_next_eq, add_sub_cancel_left]
        exact hu ((hsize i x hx y hy.1 hy.2).2.1 μ ⟨hy.1, hy'.1⟩)) hγ.1 (fun b hb => by
        have hdist : ∀ z : Fine, Blocks.d1 x z + Blocks.d1 z x' = Blocks.d1 x x' → dist (S.ef x) (S.ef z) ≤ sp S.L S.k i := fun z hz => by
          rw [WalkFamilies.dist_ef_le_dinf, hsa, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ ha.le
          exact_mod_cast (Blocks.dinf_le_d1 x z).trans ((Nat.le_of_add_right_le hz.le).trans hd)
        obtain ⟨b1, b2⟩ := shortest_pairBox S hO hO0 hγ (fourD1_lt S (hx.le.trans hjk) hd) b hb
        obtain ⟨c1, c2⟩ := between_of_shortest hγ b hb
        exact ⟨⟨hbox b1, hdist _ c1⟩, hbox b2, hdist _ c2⟩)
    rwa [hγ.2.1, hγ.2.2] at h1
  have hN2 : 1 < SequenceAverages.N0 S := by omega
  have hLi : ∀ i, 1 ≤ S.L ^ i := fun i => Nat.one_le_pow _ _ S.Lpos
  -- one step of a path
  have hstep : ∀ (x : Fine) (b : Bond (SequenceAverages.N0 S)), b.site = x → b.plus ≠ x → IsShortest x b.plus [b] ∧ Blocks.d1 x b.plus = 1 :=
    fun x b hb hne => by
      have h1 : Blocks.d1 x b.plus = 1 := le_antisymm (by have := d1_plus b; rwa [hb] at this) (Transports.d1_pos hne.symm)
      exact ⟨⟨⟨hb, trivial⟩, rfl, h1.symm⟩, h1⟩
  have hne1 : ∀ (x : Fine) ν, x + unit _ ν ≠ x := fun x ν => add_unit_ne hN2 x ν
  have hne2 : ∀ (x : Fine) ν, x - unit _ ν ≠ x := fun x ν h => hne1 (x - unit _ ν) ν (by rw [sub_add_cancel]; exact h.symm)
  have hholb : ∀ b : Bond (SequenceAverages.N0 S), U.hol [b] = U.val b := fun b => mul_one _
  -- the transported values of a form near a site, and their commutators with the twist
  have hcore : ∀ {i x}, InLayer S Ω j i x → ∀ {x' : Fine} {γ} {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty), (0 : Fin 4 → ℤ) ∈ O →
      pairBox S O hO x x' ⊆ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ i → IsShortest x x' γ → x ∈ fineSet S X → ∀ {F F' : Mat} {B : ℝ},
      sp S.L S.k i ^ 2 * ‖F‖ ≤ B → sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol γ) F' - F‖) ≤ B →
      sp S.L S.k i ^ 2 * ‖Ad (twistGauge l x) (Ad (U.hol γ) F') - Ad (U.hol γ) (Ad (twistGauge l x') F')‖ ≤
        16 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i * m i) * B := fun {i x} hx {x' γ O} hO hO0 hbox hne hd hγ hxX {F F' B} h1 h2 => by
    have hs2 : 0 < sp S.L S.k i ^ 2 := pow_pos (hs0 i) 2
    have hLi0 : (0 : ℝ) < (S.L : ℝ) ^ i := pow_pos (by linarith only [hL1]) i
    have hd1' : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
    set τ : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i with hτ
    have hτ0 : 0 < τ := div_pos hd1' hLi0
    have hτ1 : τ ≤ 1 := (div_le_one hLi0).2 (by exact_mod_cast hd)
    have hw : 1 ≤ τ ^ (-βd) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ0 hτ1 (neg_nonpos.2 hβ0)
    have hF' : sp S.L S.k i ^ 2 * ‖Ad (U.hol γ) F'‖ ≤ 2 * B := by
      have e1 := norm_le_insert' (Ad (U.hol γ) F') F
      have e2 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg (Ad (U.hol γ) F' - F)) hw) hs2.le
      have e3 := mul_le_mul_of_nonneg_left e1 hs2.le
      linarith only [e2, e3, h1, h2]
    have hp := hpath hx hO hO0 hbox hd hγ
    have e : (Blocks.d1 x x' : ℝ) * (a0 S / sp S.L S.k i * m i) = τ * m i := by
      rw [hτ, hsa, div_mul_eq_div_div, div_self ha.ne']; ring
    rw [e] at hp
    have hτm : τ * m i ≤ 1 / 2048 := (mul_le_of_le_one_left (hm0 i) hτ1).trans (hm i)
    have hlx := (hsize i x hx x hxX (hself i x)).1
    have hlx' : ‖Ad (U.hol γ) (l x')‖ ≤ 1 / 32 := by
      have := norm_le_insert' (Ad (U.hol γ) (l x')) (l x)
      linarith only [this, hp, hτm, hlx, hm i]
    have h3 := norm_twist_comm_le (hlx.trans ((hm i).trans (by norm_num))) hlx' hp F'
    have h4 := mul_le_mul_of_nonneg_left h3 hs2.le
    have h5 := mul_le_mul_of_nonneg_left hF' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (mul_nonneg hτ0.le (hm0 i)))
    show sp S.L S.k i ^ 2 * ‖Ad (expU (Complex.I • l x)) (Ad (U.hol γ) F') - Ad (U.hol γ) (Ad (expU (Complex.I • l x')) F')‖ ≤ _
    linarith only [h4, h5]
  -- the Hölder number of a twisted form at a pair
  have hhol : ∀ {i x}, InLayer S Ω j i x → ∀ {x' : Fine} {γ} {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty), (0 : Fin 4 → ℤ) ∈ O →
      pairBox S O hO x x' ⊆ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ i → IsShortest x x' γ → x ∈ fineSet S X → ∀ {F F' : Mat} {B : ℝ},
      sp S.L S.k i ^ 2 * ‖F‖ ≤ B → sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol γ) F' - F‖) ≤ B →
      sp S.L S.k i ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) *
        ‖Ad (U.hol γ) (Ad (twistGauge l x') F') - Ad (twistGauge l x) F‖) ≤ (1 + 22 * m i) * B :=
      fun {i x} hx {x' γ O} hO hO0 hbox hne hd hγ hxX {F F' B} h1 h2 => by
    have hs2 : 0 < sp S.L S.k i ^ 2 := pow_pos (hs0 i) 2
    have hLi0 : (0 : ℝ) < (S.L : ℝ) ^ i := pow_pos (by linarith only [hL1]) i
    have hd1' : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
    have h3 := hcore hx hO hO0 hbox hne hd hγ hxX h1 h2
    set τ : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i with hτ
    have hτ0 : 0 < τ := div_pos hd1' hLi0
    have hτ1 : τ ≤ 1 := (div_le_one hLi0).2 (by exact_mod_cast hd)
    have hB : 0 ≤ B := (mul_nonneg hs2.le (norm_nonneg _)).trans h1
    have hw0 : 0 ≤ τ ^ (-βd) := Real.rpow_nonneg hτ0.le _
    have hw : τ ^ (-βd) * τ ≤ 1 := by
      have e : τ ^ (-βd) * τ = τ ^ (1 - βd) := by
        rw [show 1 - βd = -βd + 1 by ring, Real.rpow_add hτ0, Real.rpow_one]
      rw [e]; exact Real.rpow_le_one hτ0.le hτ1 (by linarith only [hβ1])
    have h4 := norm_Ad_twist_le (hsize i x hx x hxX (hself i x)).1 ((hm i).trans (by norm_num)) (Ad (U.hol γ) F' - F)
    have e : Ad (U.hol γ) (Ad (twistGauge l x') F') - Ad (twistGauge l x) F = Ad (expU (Complex.I • l x)) (Ad (U.hol γ) F' - F) -
        (Ad (twistGauge l x) (Ad (U.hol γ) F') - Ad (U.hol γ) (Ad (twistGauge l x') F')) := by
      rw [Ad_sub]; show _ = _ - _ - (_ - _); unfold twistGauge; abel
    have h5 := norm_sub_le (Ad (expU (Complex.I • l x)) (Ad (U.hol γ) F' - F))
      (Ad (twistGauge l x) (Ad (U.hol γ) F') - Ad (U.hol γ) (Ad (twistGauge l x') F'))
    rw [← e] at h5
    have h6 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add_left h4 _)) (mul_nonneg hs2.le hw0)
    have h7 := mul_le_mul_of_nonneg_left h3 hw0
    have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 6 * m i by linarith only [hm0 i])
    have h9 := mul_le_mul_of_nonneg_right hw (mul_nonneg (hm0 i) hB)
    linarith only [h6, h7, h8, h9]
  -- the commutator of the twist with one difference
  have hterm : ∀ {i x}, InLayer S Ω j i x → x ∈ fineSet S X → ∀ (b : Bond (SequenceAverages.N0 S)), b.site = x → b.plus ≠ x →
      ∀ {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty), (0 : Fin 4 → ℤ) ∈ O → pairBox S O hO x b.plus ⊆ X → ∀ {F F' : Mat} {B : ℝ},
      sp S.L S.k i ^ 2 * ‖F‖ ≤ B →
      (IsShortest x b.plus [b] → sp S.L S.k i ^ 2 *
        (((Blocks.d1 x b.plus : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol [b]) F' - F‖) ≤ B) →
      sp S.L S.k i ^ 3 * ‖Ad (twistGauge l x) ((aC S)⁻¹ • (Ad (U.val b) F' - F)) -
        (aC S)⁻¹ • (Ad (U.val b) (Ad (twistGauge l b.plus) F') - Ad (twistGauge l x) F)‖ ≤ 16 * m i * B :=
      fun {i x} hx hxX b hb hne {O} hO hO0 hbox {F F' B} h1 h2 => by
    obtain ⟨g1, g2⟩ := hstep x b hb hne
    have h3 := hcore hx hO hO0 hbox hne.symm (g2.trans_le (hLi i)) g1 hxX h1 (h2 g1)
    rw [hholb, g2, Nat.cast_one] at h3
    have e : Ad (twistGauge l x) ((aC S)⁻¹ • (Ad (U.val b) F' - F)) -
        (aC S)⁻¹ • (Ad (U.val b) (Ad (twistGauge l b.plus) F') - Ad (twistGauge l x) F) =
        (aC S)⁻¹ • (Ad (twistGauge l x) (Ad (U.val b) F') - Ad (U.val b) (Ad (twistGauge l b.plus) F')) := by
      rw [Ad_smul, Ad_sub, ← smul_sub]; congr 1; abel
    rw [e, hinv]
    have hLi0 : (0 : ℝ) < (S.L : ℝ) ^ i := pow_pos (by linarith only [hL1]) i
    have e2 : sp S.L S.k i ^ 3 * ((a0 S)⁻¹ * ‖Ad (twistGauge l x) (Ad (U.val b) F') - Ad (U.val b) (Ad (twistGauge l b.plus) F')‖) =
        (S.L : ℝ) ^ i * (sp S.L S.k i ^ 2 * ‖Ad (twistGauge l x) (Ad (U.val b) F') - Ad (U.val b) (Ad (twistGauge l b.plus) F')‖) := by
      rw [hsa]; field_simp
    rw [e2]
    refine (mul_le_mul_of_nonneg_left h3 hLi0.le).trans_eq ?_
    field_simp
  have hB0 : ∀ i, 0 ≤ d i * (ρ₀ i / CJ) := fun i => mul_nonneg (hd0 i) (div_nonneg (hρ₀ i) hCJ.le)
  have hfin : ∀ {i} {c T : ℝ}, 0 ≤ c → c ≤ 2 ^ 9 → T ≤ (1 + c * m i) * (d i * (ρ₀ i / CJ)) →
      T ≤ 1 * ((1 + 2 ^ 9 * m i) * (d i * ρ₀ i) / CJ) := fun {i c T} _ hc h => by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hm0 i)) (hB0 i)
    have e : 1 * ((1 + 2 ^ 9 * m i) * (d i * ρ₀ i) / CJ) = d i * (ρ₀ i / CJ) + 2 ^ 9 * m i * (d i * (ρ₀ i / CJ)) := by ring
    rw [e]; linarith only [h, h1]
  have hnX : ∀ {i x}, InLayer S Ω j i x → x ∈ fineSet S X → ‖l x‖ ≤ m i := fun {i x} hx hxX => (hsize i x hx x hxX (hself i x)).1
  have hsup : ∀ {i x}, InLayer S Ω j i x → x ∈ fineSet S X → ∀ (r : ℕ) {F : Mat}, sp S.L S.k i ^ r * ‖F‖ ≤ d i * (ρ₀ i / CJ) →
      sp S.L S.k i ^ r * ‖Ad (twistGauge l x) F‖ ≤ (1 + 6 * m i) * (d i * (ρ₀ i / CJ)) := fun {i x} hx hxX r {F} h => by
    have h1 := norm_Ad_twist_le (hnX hx hxX) ((hm i).trans (by norm_num)) F
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos (hs0 i) r).le
    have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 6 * m i by linarith only [hm0 i])
    exact (show _ ≤ _ from h2).trans (by linarith only [h3])
  have hplaq : ∀ {μ ν x}, PlaqIn (fineSet S X) μ ν x → PlaqIn (fineSet S X) ν μ x := fun {μ ν x} hP =>
    ⟨hP.1, hP.2.2.1, hP.2.1, by rw [add_right_comm]; exact hP.2.2.2⟩
  have hpq : ∀ {i μ ν x}, InLayer S Ω j i x → μ ≠ ν → PlaqIn (fineSet S X) μ ν x → ∀ {V : Cfg},
      hs ((plaq V μ ν x : Mat) - 1) ≤ d i * ρ₀ i * (a0 S / sp S.L S.k i) ^ 2 →
      hs ((plaq V μ ν x : Mat) - 1) ≤ 1 * ((1 + 2 ^ 9 * m i) * (d i * ρ₀ i)) * (a0 S / sp S.L S.k i) ^ 2 :=
    fun {i μ ν x} _ _ _ {V} h => h.trans (mul_le_mul_of_nonneg_right (by
      have := mul_nonneg (hm0 i) (mul_nonneg (hd0 i) (hρ₀ i)); linarith only [this]) (sq_nonneg _))
  have hJ : ∀ {μ x}, IsInteriorBond S (fineSet S X) μ x → J μ x ∈ G.lieC := fun {μ x} hI => by
    rw [hq.second μ x hI]
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (Ds2_mem_at hG _ hUr fun ν hν =>
      ⟨hq.K_mem ν μ x hν (hplaq (hI.2 ν hν).1), hq.K_mem ν μ _ hν (hplaq (hI.2 ν hν).2)⟩)
      (D0_mem_at hG _ hUr (hq.ψ_mem _ hI.1.1) (hq.ψ_mem _ hI.1.2))) (hq.p_mem μ x hI)
  refine
    { rep := fun μ x hx => ?_
      real_mem := hq.real_mem
      pair_mem := fun μ x => G.complexified.mul_mem (G.complexified.mul_mem (hsm x) (hq.pair_mem μ x)) (G.complexified.inv_mem (hsm _))
      form_mem := fun μ x hx => ?_
      plaq_real := fun i x hx μ ν hne hP => hpq hx hne hP (hq.plaq_real i x hx μ ν hne hP)
      plaq_pair := fun i x hx μ ν hne hP => ?_
      form_sup := fun i x hx μ hb => ?_
      form_grad := fun i x hx μ ν hP => ?_
      K_mem := fun μ ν x hne hP => GaugeGroup.Ad_mem_lieC hG (hsm x) (hq.K_mem μ ν x hne hP)
      ψ_mem := fun x hx => GaugeGroup.Ad_mem_lieC hG (hsm x) (hq.ψ_mem x hx)
      p_mem := fun μ x hI => ?_
      K_skew := fun μ ν x hne hP => by simp only [hq.K_skew μ ν x hne hP, Ad_neg]
      second := fun μ x hI => by simp only [twistRest]; abel
      K_sup := fun i x hx μ ν hne hP => hfin (by norm_num) (by norm_num) (hsup hx hP.1 2 (hq.K_sup i x hx μ ν hne hP))
      K_holder := fun i x hx μ ν x' γ hne hbox hxx hd hγ => ?_
      ψ_sup := fun i x hx hxX => hfin (by norm_num) (by norm_num) (hsup hx hxX 2 (hq.ψ_sup i x hx hxX))
      ψ_holder := fun i x hx x' γ hbox hxx hd hγ => ?_
      p_sup := fun i x hx μ hI => ?_ }
  · -- `𝐔^s = e^{ia₀A''}U`
    obtain ⟨h1, h2⟩ := hAdl hx
    obtain ⟨h3, h4⟩ := hA2 hx
    rw [gauge_twist_eq Ub l (by linarith only [h1, h2]), hq.rep μ x hx, ← mul_assoc]
    congr 1
    refine Units.ext ?_
    rw [Units.val_mul, expU_val, expU_val, expU_val, mul_smul, mul_smul,
        RetainedSmallField.movedForm, smul_inv_smul₀ hcast]
    exact (exp_I_psi (by have := log_two_gt_eighth; linarith only [h3, h4, this])).symm
  · obtain ⟨h1, h2⟩ := hAdl hx
    obtain ⟨h3, h4⟩ := hA2 hx
    refine (G.lieCSubmodule hG).smul_mem _ (psi_mem hG ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _
      (psi_mem hG (hl x) ((G.lieCSubmodule hG).neg_mem (GaugeGroup.Ad_mem_lieC hG (hq.pair_mem μ x) (hl _))) ?_)))
      ((G.lieCSubmodule hG).smul_mem _ (hq.form_mem μ x hx)) ?_)
    · rw [norm_neg]; linarith only [h1, h2]
    · linarith only [h3, h4]
  · -- the plaquettes
    have e : ((plaq (Ub.gauge (twistGauge l)) μ ν x : GLN) : Mat) - 1 = Ad (expU (Complex.I • l x)) ((plaq Ub μ ν x : Mat) - 1) := by
      rw [plaq_gauge, ← Ad_sub_one]; rfl
    have hlx := hnX hx hP.1
    have h1 := hs_Ad_exp_sub_le (hlx.trans ((hm i).trans (by norm_num))) ((plaq Ub μ ν x : Mat) - 1)
    have h2 := hs_add_le (Ad (expU (Complex.I • l x)) ((plaq Ub μ ν x : Mat) - 1) - ((plaq Ub μ ν x : Mat) - 1)) ((plaq Ub μ ν x : Mat) - 1)
    rw [sub_add_cancel] at h2
    have h3 := hq.plaq_pair i x hx μ ν hne hP
    have h4 := mul_le_mul_of_nonneg_right hlx (hs_nonneg ((plaq Ub μ ν x : Mat) - 1))
    have h5 := mul_le_mul_of_nonneg_left h3 (hm0 i)
    have h6 : 0 ≤ m i * (d i * ρ₀ i * (a0 S / sp S.L S.k i) ^ 2) := mul_nonneg (hm0 i) (mul_nonneg (mul_nonneg (hd0 i) (hρ₀ i)) (sq_nonneg _))
    rw [e]
    linarith only [h1, h2, h3, h4, h5, h6]
  · -- the values of `A''`
    obtain ⟨h1, h2⟩ := hA1 hx hb
    have hqm := hsmall (i := i) (hm0 i) (hm i)
    have h2' := hsmall (i := i) (hdρ i) (hdρ' i)
    have h3 := psi_lipschitz (X := 0) (Y := 0) (X' := aC S • twistForm Ub l μ x) (Y' := aC S • A' μ x) (by rw [norm_zero]; norm_num)
      (by rw [norm_zero]; norm_num) (h1.trans (by linarith only [hqm])) (h2.trans (h2'.trans (by norm_num)))
    rw [psi_zero_zero, sub_zero, sub_zero, sub_zero, norm_zero, zero_mul, add_zero] at h3
    have h4 := norm_add₃_le (a := psi (aC S • twistForm Ub l μ x) (aC S • A' μ x) - aC S • twistForm Ub l μ x - aC S • A' μ x)
      (b := aC S • A' μ x) (c := aC S • twistForm Ub l μ x)
    rw [sub_add_cancel, sub_add_cancel] at h4
    have h5 : ‖aC S • A' μ x‖ * ‖aC S • twistForm Ub l μ x‖ ≤ 1 / 64 * (9 * (a0 S / sp S.L S.k i * m i)) :=
      mul_le_mul (h2.trans h2') h1 (norm_nonneg _) (by norm_num)
    have h6 : ‖psi (aC S • twistForm Ub l μ x) (aC S • A' μ x)‖ ≤ a0 S / sp S.L S.k i * (d i * ρ₁ i + 45 * m i) := by
      linarith only [h1, h2, h3, h4, h5]
    show sp S.L S.k i * ‖(aC S)⁻¹ • psi (aC S • twistForm Ub l μ x) (aC S • A' μ x)‖ ≤ _
    rw [hinv]
    have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos (hs0 i) (inv_pos.2 ha)).le
    have e : sp S.L S.k i * (a0 S)⁻¹ * (a0 S / sp S.L S.k i * (d i * ρ₁ i + 45 * m i)) = d i * ρ₁ i + 45 * m i := by
      have := (hs0 i).ne'; field_simp
    rw [e] at h7
    linarith only [h7, hm0 i]
  · -- the differences of `A''`
    have hb : x ∈ bondsOf (fineSet S X) ν := ⟨hP.1, hP.2.2.1⟩
    have hbμ : x ∈ bondsOf (fineSet S X) μ := ⟨hP.1, hP.2.1⟩
    have hb' : x + unit _ μ ∈ bondsOf (fineSet S X) ν := ⟨hP.2.1, hP.2.2.2⟩
    obtain ⟨h1, h2⟩ := hA1 hx hb
    have g1 := norm_grad_twistForm_le hUg (hsu i) (hdρ i) (hdρ' i) (hm0 i) (hm' i) (hq.rep ν x hb) (hq.rep ν _ hb') (hq.form_sup i x hx ν hb)
      (hq.form_grad i x hx μ ν hP) (hat hx hb) (hat hx hbμ).der (hat' hx hb') ((hsize i x hx x hP.1 (hself i x)).2.2 μ ν hP)
    have g2 := norm_Ad_smul_sub_le_of_gradU (hs0 i) (hq.form_grad i x hx μ ν hP)
    have hqm := hsmall (i := i) (hm0 i) (hm i)
    have h2' := hsmall (i := i) (hdρ i) (hdρ' i)
    have hq2 : (a0 S / sp S.L S.k i) ^ 2 ≤ 1 := pow_le_one₀ (hq0 i) (hq1 i)
    have hq2m : (a0 S / sp S.L S.k i) ^ 2 * m i ≤ 1 / 2048 := (mul_le_of_le_one_left (hm0 i) hq2).trans (hm i)
    have hq2ρ : (a0 S / sp S.L S.k i) ^ 2 * (d i * ρ₁ i) ≤ 1 / 64 := (mul_le_of_le_one_left (hdρ i) hq2).trans (hdρ' i)
    set Y₁ := aC S • twistForm Ub l ν x with hY₁
    set Y₂ := aC S • A' ν x with hY₂
    set Z₁ := Ad (U μ x) (aC S • twistForm Ub l ν (x + unit _ μ)) with hZ₁
    set Z₂ := Ad (U μ x) (aC S • A' ν (x + unit _ μ)) with hZ₂
    have k1 := norm_le_insert' Z₁ Y₁
    have k2 := norm_le_insert' Z₂ Y₂
    have k3 : ‖Z₂‖ ≤ 1 / 32 := by linarith only [k2, h2, h2', g2, hq2ρ]
    have h3 := psi_lipschitz (X := Y₁) (Y := Y₂) (X' := Z₁) (Y' := Z₂) (h1.trans (by linarith only [hqm])) (h2.trans (h2'.trans (by norm_num)))
      (by linarith only [k1, h1, hqm, g1, hq2m]) k3
    have h4 := norm_add₃_le (a := psi Z₁ Z₂ - psi Y₁ Y₂ - (Z₁ - Y₁) - (Z₂ - Y₂)) (b := Z₂ - Y₂) (c := Z₁ - Y₁)
    rw [sub_add_cancel, sub_add_cancel] at h4
    have h5 : ‖Z₂‖ * ‖Z₁ - Y₁‖ ≤ 1 / 32 * (33 * ((a0 S / sp S.L S.k i) ^ 2 * m i)) := mul_le_mul k3 g1 (norm_nonneg _) (by norm_num)
    have h6 : ‖Y₁‖ * ‖Z₂ - Y₂‖ ≤ 9 * m i * ((a0 S / sp S.L S.k i) ^ 2 * (1 / 64)) :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hm0 i) (hq1 i)) (by norm_num)))
        (g2.trans (mul_le_mul_of_nonneg_left (hdρ' i) (sq_nonneg _))) (norm_nonneg _) (by linarith only [hm0 i])
    have h7 : ‖psi Z₁ Z₂ - psi Y₁ Y₂‖ ≤ (a0 S / sp S.L S.k i) ^ 2 * (d i * ρ₁ i + 333 * m i) := by
      linarith only [h3, h4, h5, h6, g1, g2]
    have e : Transports.gradU (aC S) U (RetainedSmallField.movedForm S (twistForm Ub l) A') (μ,
        ν) x = (aC S)⁻¹ • ((aC S)⁻¹ • (psi Z₁ Z₂ - psi Y₁ Y₂)) := by
      show (aC S)⁻¹ • (Ad (U μ x) ((aC S)⁻¹ • psi (aC S • twistForm Ub l ν (x + unit _ μ)) (aC S • A' ν (x + unit _ μ))) - (aC S)⁻¹ • psi Y₁ Y₂) = _
      rw [Ad_smul, Ad_psi, smul_sub (aC S)⁻¹ (psi Z₁ Z₂)]
    rw [e, hinv, hinv]
    have h8 := mul_le_mul_of_nonneg_left h7 (pow_pos (mul_pos (hs0 i) (inv_pos.2 ha)) 2).le
    have e2 : (sp S.L S.k i * (a0 S)⁻¹) ^ 2 * ((a0 S / sp S.L S.k i) ^ 2 * (d i * ρ₁ i + 333 * m i)) = d i * ρ₁ i + 333 * m i := by
      have := (hs0 i).ne'; field_simp
    rw [e2] at h8
    linarith only [h8, hm0 i]
  · -- the values of the third form
    have hK' : ∀ ν, ν ≠ μ → _ := fun ν hν => And.intro
      (GaugeGroup.Ad_mem_lieC hG (hsm x) (hq.K_mem ν μ x hν (hplaq (hI.2 ν hν).1)))
      (GaugeGroup.Ad_mem_lieC hG (hsm (x - unit _ ν)) (hq.K_mem ν μ _ hν (hplaq (hI.2 ν hν).2)))
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC hG (hsm x) (hJ hI)) (Ds2_mem_at hG _ hUr hK'))
      (D0_mem_at hG _ hUr (GaugeGroup.Ad_mem_lieC hG (hsm x) (hq.ψ_mem _ hI.1.1)) (GaugeGroup.Ad_mem_lieC hG (hsm _) (hq.ψ_mem _ hI.1.2)))
  · have hP := (RetainedSmallField.plaqIn_of_box hbox (by have := fourD1_lt S (hx.le.trans hjk) hd; omega)).1
    exact hfin (by norm_num) (by norm_num) (hhol hx (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) hbox hxx hd hγ hP.1
      (hq.K_sup i x hx μ ν hne hP) (hq.K_holder i x hx μ ν x' γ hne hbox hxx hd hγ))
  · have hP := (RetainedSmallField.sites_of_box hbox (by have := fourD1_lt S (hx.le.trans hjk) hd; omega)).1
    exact hfin (by norm_num) (by norm_num) (hhol hx siteOffsets_nonempty (by simp [siteOffsets]) hbox hxx hd hγ hP
      (hq.ψ_sup i x hx hP) (hq.ψ_holder i x hx x' γ hbox hxx hd hγ))
  · -- the remainder
    have hxX := hI.1.1
    have c0 := hsup hx hxX 3 (hq.p_sup i x hx μ hI)
    have c1 : ∀ ν, sp S.L S.k i ^ 3 * ‖Ad (twistGauge l x) (if ν ≠ μ then Dbw (aC S) U ν (K ν μ) x else 0) -
        (if ν ≠ μ then Dbw (aC S) U ν (fun x => Ad (twistGauge l x) (K ν μ x)) x else 0)‖ ≤ 16 * m i * (d i * (ρ₀ i / CJ)) := fun ν => by
      split_ifs with hν
      · have hbox := pairBox_plaq_sub hX hN hν (hI.2 ν hν).1 (hI.2 ν hν).2
        exact hterm hx hxX ⟨x, ν, false⟩ rfl (hne2 x ν) (squareOffsets_nonempty ν μ) (by simp [squareOffsets]) hbox
          (hq.K_sup i x hx ν μ hν (hplaq (hI.2 ν hν).1)) fun hγ =>
            hq.K_holder i x hx ν μ _ _ hν hbox (hne2 x ν).symm ((hstep x ⟨x, ν, false⟩ rfl (hne2 x ν)).2.trans_le (hLi i)) hγ
      · rw [show Ad (twistGauge l x) 0 = 0 from map_zero (RelativeAverage.AdL (twistGauge l x)), sub_zero, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (hm0 i)) (hB0 i)
    have hbox := pairBox_bond_sub hX hN hI.1
    have c2 := hterm hx hxX ⟨x, μ, true⟩ rfl (hne1 x μ) siteOffsets_nonempty (by simp [siteOffsets]) hbox (hq.ψ_sup i x hx hxX) fun hγ =>
      hq.ψ_holder i x hx _ _ hbox (hne1 x μ).symm ((hstep x ⟨x, μ, true⟩ rfl (hne1 x μ)).2.trans_le (hLi i)) hγ
    have e : twistRest U l J K ψ μ x = Ad (twistGauge l x) (p μ x) +
        ((∑ ν, (Ad (twistGauge l x) (if ν ≠ μ then Dbw (aC S) U ν (K ν μ) x else 0) -
          (if ν ≠ μ then Dbw (aC S) U ν (fun x => Ad (twistGauge l x) (K ν μ x)) x else 0))) +
        (Ad (twistGauge l x) (D0 (aC S) U ψ μ x) - D0 (aC S) U (fun x => Ad (twistGauge l x) (ψ x)) μ x)) := by
      have e1 : Ad (twistGauge l x) (Ds2 (aC S) U K μ x) = ∑ ν, Ad (twistGauge l x) (if ν ≠ μ then Dbw (aC S) U ν (K ν μ) x else 0) :=
        map_sum (RelativeAverage.AdL (twistGauge l x)) _ _
      rw [Finset.sum_sub_distrib, ← e1, twistRest, hq.second μ x hI, Ad_add, Ad_add]
      show _ - (∑ ν, if ν ≠ μ then Dbw (aC S) U ν (fun x => Ad (twistGauge l x) (K ν μ x)) x else 0) - _ = _
      abel
    refine hfin (c := 86) (by norm_num) (by norm_num) ?_
    rw [e]
    have hs3 := pow_pos (hs0 i) 3
    have k1 := mul_le_mul_of_nonneg_left (norm_add₃_le (a := Ad (twistGauge l x) (p μ x))
      (b := ∑ ν, (Ad (twistGauge l x) (if ν ≠ μ then Dbw (aC S) U ν (K ν μ) x else 0) -
          (if ν ≠ μ then Dbw (aC S) U ν (fun x => Ad (twistGauge l x) (K ν μ x)) x else 0)))
      (c := Ad (twistGauge l x) (D0 (aC S) U ψ μ x) - D0 (aC S) U (fun x => Ad (twistGauge l x) (ψ x)) μ x)) hs3.le
    have k2 := mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ fun ν => Ad (twistGauge l x) (if ν ≠ μ then Dbw (aC S) U ν (K ν μ) x else 0) -
          (if ν ≠ μ then Dbw (aC S) U ν (fun x => Ad (twistGauge l x) (K ν μ x)) x else 0)) hs3.le
    rw [Finset.mul_sum] at k2
    have k3 := k2.trans (Finset.sum_le_sum fun ν _ => c1 ν)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k3
    rw [← add_assoc]
    refine k1.trans ?_
    have c2' : sp S.L S.k i ^ 3 * ‖Ad (twistGauge l x) (D0 (aC S) U ψ μ x) - D0 (aC S) U (fun x => Ad (twistGauge l x) (ψ x)) μ x‖ ≤
      16 * m i * (d i * (ρ₀ i / CJ)) := c2
    push_cast at k3
    linarith only [c0, k3, c2']

end Twist

end CoreLean.WilsonLoop

end
