/-
The factorisation of the term of a pair `(𝐃¹ ∪ 𝐃², P¹ ∪ P²)` of the activities (the proof of `lem:fluctuation-identity`(iii)
of BALABAN_CORE.tex, at the step).

* `forms_all`: the numbers of the bounds of `Q(s)`, `B(s)` for all the centres at once;
* `actTerm_mul`: the integrand is a product; `fDP_mul`: the integral over both Gaussian variables;
* `fPair_term_mul`: the integral over the parameters.
-/
module

public import CoreLean.ParamTermMul
public import CoreLean.StepActH
public import CoreLean.StepActFact

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-! ### The integrand -/

section Integrand

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
  {𝔊₁ 𝔊₂ : Finset Gm} {D₁ D₂ : Finset (Finset (scaleGrid S n).Idx)} {P₁ P₂ : Finset (Bd S n)}

omit [NeZero N] in
lemma FluctData.Y0_union (𝔊₁ 𝔊₂ : Finset Gm) (D₁ D₂ : Finset (Finset (scaleGrid S n).Idx)) :
    d.Y0 (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) = d.Y0 𝔊₁ D₁ ∪ d.Y0 𝔊₂ D₂ := by
  unfold FluctData.Y0
  rw [Finset.union_biUnion, Finset.union_biUnion]
  exact Finset.union_union_union_comm _ _ _ _

omit [NeZero N] in
lemma FluctData.Z0_union (𝔊₁ 𝔊₂ : Finset Gm) (D₁ D₂ : Finset (Finset (scaleGrid S n).Idx)) (P₁ P₂ : Finset (Bd S n)) :
    d.Z0 (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂) = d.Z0 𝔊₁ D₁ P₁ ∪ d.Z0 𝔊₂ D₂ P₂ := by
  have hf : endCubes (P₁ ∪ P₂) = endCubes P₁ ∪ endCubes P₂ := by
    unfold endCubes
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun c _ => ?_
    simp only [Finset.mem_union, or_and_right, exists_or]
  show d.Y0 _ _ ∪ endCubes _ = (d.Y0 _ _ ∪ endCubes _) ∪ (d.Y0 _ _ ∪ endCubes _)
  rw [d.Y0_union, hf]
  exact Finset.union_union_union_comm _ _ _ _

omit [NeZero N] in
lemma FluctData.Y0_sub (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n)) :
    d.Y0 𝔊' D ⊆ d.Z0 𝔊' D P := Finset.subset_union_left

omit [NeZero N] in
/-- A bond of `P` has both ends in `Z_0`. -/
lemma FluctData.P_sub (hn : n ≤ S.k) (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) {P : Finset (Bd S n)}
    {b : Bd S n} (hb : b ∈ P) (hbS : b ∈ Sb) : b ∈ S₀ S n Sb (d.Z0 𝔊' D P) := by
  obtain ⟨c, hc⟩ := cubesAt_nonempty (S := S) hn (levelPoint S n b.2)
  obtain ⟨c', hc'⟩ := cubesAt_nonempty (S := S) hn (levelPoint S n (b.2 + unit _ b.1))
  have h1 := (Finset.mem_filter.1 hc).2
  have h2 := (Finset.mem_filter.1 hc').2
  exact ⟨hbS, mem_iUnion₂.2 ⟨c, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inl h1⟩), h1⟩,
    mem_iUnion₂.2 ⟨c', Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inr h2⟩), h2⟩⟩

omit [NeZero N] in
lemma cut_congr {R : Set (Bd S n)} {B B' : Fd N S n} (h : ∀ b ∈ R, B b.1 b.2 = B' b.1 b.2) : cut R B = cut R B' := by
  funext μ y
  unfold cut
  split_ifs with hb
  · exact h (μ, y) hb
  · rfl

omit [NeZero N] in
/-- **The integrand of `(𝐃¹ ∪ 𝐃², P¹ ∪ P²)`** is the product of the integrands of the two pairs. -/
theorem FluctData.actTerm_mul (hM : 6 ≤ (S.L : ℝ) ^ S.mM) {Y : Finset (scaleGrid S n).Idx} {Z₁ Z₂ Z : Finset (scaleGrid S (n + 1)).Idx}
    (h : Sep hj (d.Z0 𝔊₁ D₁ P₁) (d.Z0 𝔊₂ D₂ P₂) Y Z₁ Z₂ Z) (h𝔊 : Disjoint 𝔊₁ 𝔊₂) (hD₁ : ∀ X ∈ D₁, X.Nonempty)
    (hP₁ : ∀ b ∈ P₁, b ∈ Sb) (hP₂ : ∀ b ∈ P₂, b ∈ Sb) (l : Pr) {B B₁ B₂ : Fd N S n}
    (e₁ : ∀ b ∈ S₀ S n Sb (d.Z0 𝔊₁ D₁ P₁), B b.1 b.2 = B₁ b.1 b.2)
    (e₂ : ∀ b ∈ S₀ S n Sb (d.Z0 𝔊₂ D₂ P₂), B b.1 b.2 = B₂ b.1 b.2) :
    d.actTerm (𝔊₁ ∪ 𝔊₂) l (D₁ ∪ D₂) (d.cutF (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂)) B =
      d.actTerm 𝔊₁ l D₁ (d.cutF 𝔊₁ D₁ P₁) B₁ * d.actTerm 𝔊₂ l D₂ (d.cutF 𝔊₂ D₂ P₂) B₂ := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  have s₁ : d.Y0 𝔊₁ D₁ ⊆ d.Z0 𝔊₁ D₁ P₁ := d.Y0_sub _ _ _
  have s₂ : d.Y0 𝔊₂ D₂ ⊆ d.Z0 𝔊₂ D₂ P₂ := d.Y0_sub _ _ _
  have inY : ∀ {𝔊 : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)} {X}, X ∈ D → X ⊆ d.Y0 𝔊 D := fun hX _ hc =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, hX, hc⟩)
  have inG : ∀ {𝔊 : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)} {g}, g ∈ 𝔊 → d.D g ⊆ d.Y0 𝔊 D := fun hg _ hc =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hg, hc⟩)
  have c₁ : ∀ X, X ⊆ d.Y0 𝔊₁ D₁ → cut (S₀ S n Sb X) B = cut (S₀ S n Sb X) B₁ := fun X hX =>
    cut_congr fun b hb => e₁ b (S₀_mono (hX.trans s₁) hb)
  have c₂ : ∀ X, X ⊆ d.Y0 𝔊₂ D₂ → cut (S₀ S n Sb X) B = cut (S₀ S n Sb X) B₂ := fun X hX =>
    cut_congr fun b hb => e₂ b (S₀_mono (hX.trans s₂) hb)
  have hDd : Disjoint D₁ D₂ := Finset.disjoint_left.2 fun X h1 h2 => by
    obtain ⟨c, hc⟩ := hD₁ X h1
    exact Finset.disjoint_left.1 h.disj (s₁ (inY h1 hc)) (s₂ (inY h2 hc))
  have hPd : Disjoint P₁ P₂ := Finset.disjoint_left.2 fun b h1 h2 =>
    h.S₀_disj (d.P_sub hn 𝔊₁ D₁ h1 (hP₁ b h1)) (d.P_sub hn 𝔊₂ D₂ h2 (hP₂ b h2))
  have m1 : d.mayer l (D₁ ∪ D₂) B = d.mayer l D₁ B₁ * d.mayer l D₂ B₂ := by
    unfold FluctData.mayer
    rw [Finset.prod_union hDd]
    exact congrArg₂ _ (Finset.prod_congr rfl fun X hX => by rw [c₁ X (inY hX)])
      (Finset.prod_congr rfl fun X hX => by rw [c₂ X (inY hX)])
  have m2 : ∏ g ∈ 𝔊₁ ∪ 𝔊₂, d.X g l (cut (S₀ S n Sb (d.D g)) B) =
      (∏ g ∈ 𝔊₁, d.X g l (cut (S₀ S n Sb (d.D g)) B₁)) * ∏ g ∈ 𝔊₂, d.X g l (cut (S₀ S n Sb (d.D g)) B₂) := by
    rw [Finset.prod_union h𝔊]
    exact congrArg₂ _ (Finset.prod_congr rfl fun g hg => by rw [c₁ _ (inG hg)])
      (Finset.prod_congr rfl fun g hg => by rw [c₂ _ (inG hg)])
  have m3 : d.cutF (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂) B = d.cutF 𝔊₁ D₁ P₁ B₁ * d.cutF 𝔊₂ D₂ P₂ B₂ := by
    have k1 : (Finset.univ.filter fun b => b ∈ S₀ S n Sb (d.Y0 (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂))) =
        (Finset.univ.filter fun b => b ∈ S₀ S n Sb (d.Y0 𝔊₁ D₁)) ∪ Finset.univ.filter fun b => b ∈ S₀ S n Sb (d.Y0 𝔊₂ D₂) := by
      rw [← Finset.filter_or]
      exact Finset.filter_congr fun b _ => h.S₀_iff hM (d.Y0_union _ _ _ _) s₁ s₂ b
    have k2 : Disjoint (Finset.univ.filter fun b => b ∈ S₀ S n Sb (d.Y0 𝔊₁ D₁))
        (Finset.univ.filter fun b => b ∈ S₀ S n Sb (d.Y0 𝔊₂ D₂)) := Finset.disjoint_left.2 fun b h1 h2 =>
      h.S₀_disj (S₀_mono s₁ (Finset.mem_filter.1 h1).2) (S₀_mono s₂ (Finset.mem_filter.1 h2).2)
    unfold FluctData.cutF
    rw [k1, Finset.prod_union k2, Finset.prod_union hPd, ← Complex.ofReal_mul]
    congr 1
    rw [mul_mul_mul_comm]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_)
    · exact Finset.prod_congr rfl fun b hb => by rw [e₁ b (S₀_mono s₁ (Finset.mem_filter.1 hb).2)]
    · exact Finset.prod_congr rfl fun b hb => by rw [e₁ b (d.P_sub hn 𝔊₁ D₁ hb (hP₁ b hb))]
    · exact Finset.prod_congr rfl fun b hb => by rw [e₂ b (S₀_mono s₂ (Finset.mem_filter.1 hb).2)]
    · exact Finset.prod_congr rfl fun b hb => by rw [e₂ b (d.P_sub hn 𝔊₂ D₂ hb (hP₂ b hb))]
  unfold FluctData.actTerm
  rw [m1, m2, m3, smul_mul_smul_comm, smul_mul_smul_comm]

end Integrand

/-! ### The integral -/

section Integral

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸] {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- **The numbers of `forms` do not depend on the centre.** -/
theorem ActStep.forms_all {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) {κ' : ℝ} (hκ : 0 ≤ κ')
    (hκM : 2 ^ 17 * κ' ≤ F.δI * (S.L : ℝ) ^ S.mM)
    (hexp : CA * Real.exp (32 * κ') * Real.exp (-cA * (S.L : ℝ) ^ S.mM) ≤ cA * (((S.L : ℝ) ^ S.mM) ^ (4 : ℕ))⁻¹)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) :
    ∃ η b b₂ τ : ℝ, 0 ≤ η ∧ alpG N cA ((S.L : ℝ) ^ S.mM) ≤ 1 / 4 * F.γf / 2 ∧
    4 * ((alpG N cA ((S.L : ℝ) ^ S.mM) + η) / (1 / 4 * F.γf) ^ (2 : ℕ) * b ^ (2 : ℕ) +
      ((alpG N cA ((S.L : ℝ) ^ S.mM) + η) / (1 / 4 * F.γf) ^ (2 : ℕ) + 1 / (2 * (1 / 4 * F.γf))) * b₂ ^ (2 : ℕ)) ≤ τ ∧
    τ ≤ 1 / 4 ∧ 1 < CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) ∧
    ∀ (Y : Finset (scaleGrid S n).Idx) (W : Finset (scaleGrid S (n + 1)).Idx), coarseSet S hj Y ⊆ W →
      ∀ (s : (scaleGrid S (n + 1)).Idx → ℂ), (∀ C, C ∉ W → s C = 0) → (∀ C, C ∉ coarseSet S hj Y → ‖s C‖ ≤ Real.exp κ') →
      ∀ w : QuadCoord hG (S := TT), A.AdmT W CA U w →
        FormAt (A.Qs Sb Y s (pt hG U w)) (1 / 4 * F.γf) η ∧
        (∀ z, nsq (((A.Bs Sb Y s (pt hG U w)).map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z) ∧
        (∀ z, nsq (((A.Bs Sb Y s (pt hG U w)).map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z) := by
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  have hM6 := A.side_ge
  rw [← hMe] at hexp hM6 ⊢
  obtain ⟨-, -, hCA2, -, hall⟩ := hc
  obtain ⟨ht1, hε, hα, η, b, b₂, τ, hη0, hη, hb, hb₂, hτ, hτ4, -, -⟩ := hall κ' M (CA * M ^ (4 : ℕ)) (A.epsA κ') hκ
    (by linarith only [hM6]) le_rfl hexp (A.epsA_nonneg κ') (le_of_eq (by rw [hMe]; rfl))
  refine ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, ht1, fun Y W hW s hs0 hs w hw => ?_⟩
  have hadm : ∀ t : ℂ, ‖t‖ < CA * M ^ (4 : ℕ) → Admissible A.hD F.RW
      (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U (mixW hG t w)) := fun t ht =>
    hw t (by rw [← hMe]; exact ht.le)
  have hQ := A.Qs_formAt hW hs0 hκ hκM hs hU ht1 hadm hSb hε
  obtain ⟨hB1, hB2⟩ := A.Bs_bounds hW hs0 hκ hκM hs hU ht1 hadm hSb
  exact ⟨⟨hQ.mem, hQ.low, fun x => (hQ.im x).trans (mul_le_mul_of_nonneg_right hη (len_nonneg x))⟩,
    fun z => nsq_transpose_le _ ((norm_reM_le _).trans (hB1.trans hb)) z, fun z => nsq_transpose_le _ (hB2.trans hb₂) z⟩

lemma ActStep.AdmT.mono {A : ActStep hG rM F hj hmw hC ΩD γ CD} {W W' : Finset (scaleGrid S (n + 1)).Idx} {CA : ℝ}
    {U : Config N (SequenceAverages.N0 (TT))} {w : QuadCoord hG (S := TT)} (h : A.AdmT W CA U w) (hW : W' ⊆ W) :
    A.AdmT W' CA U w := fun t ht => (h t ht).mono (A.Zm_mono hW)

variable {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)
  {𝔊₁ 𝔊₂ : Finset Gm} {D₁ D₂ : Finset (Finset (scaleGrid S n).Idx)} {P₁ P₂ : Finset (Bd S n)}
  {Y : Finset (scaleGrid S n).Idx} {Z₁ Z₂ Z : Finset (scaleGrid S (n + 1)).Idx}
  (h : Sep hj (d.Z0 𝔊₁ D₁ P₁) (d.Z0 𝔊₂ D₂ P₂) Y Z₁ Z₂ Z) (h𝔊 : Disjoint 𝔊₁ 𝔊₂)
  (hD₁ : ∀ X ∈ D₁, Meets Λ X) (hD₂ : ∀ X ∈ D₂, Meets Λ X) (hP₁ : ∀ b ∈ P₁, b ∈ Sb) (hP₂ : ∀ b ∈ P₂, b ∈ Sb)

include hc hcond hU hSb h h𝔊 hD₁ hD₂ hP₁ hP₂ in
/-- **The integral of the pair `(𝐃¹ ∪ 𝐃², P¹ ∪ P²)`** at `|s| ≤ e^{4κ+1}` is the product of the integrals of the two pairs. -/
theorem fDP_mul {w : QuadCoord hG (S := TT)} (hw : A.AdmT Z CA U w) {l : Pr} (hl : l ∈ 𝓛)
    {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs : ∀ C, ‖s C‖ ≤ Real.exp (4 * κ + 1)) :
    A.fDP d Y (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (d.cutF (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂)) (A.ext0 Y Z s) (pt hG U w) 0 l =
      A.fDP d (d.Z0 𝔊₁ D₁ P₁) 𝔊₁ D₁ (d.cutF 𝔊₁ D₁ P₁) (A.ext0 (d.Z0 𝔊₁ D₁ P₁) Z₁ s) (pt hG U w) 0 l *
        A.fDP d (d.Z0 𝔊₂ D₂ P₂) 𝔊₂ D₂ (d.cutF 𝔊₂ D₂ P₂) (A.ext0 (d.Z0 𝔊₂ D₂ P₂) Z₂ s) (pt hG U w) 0 l := by
  have hκ1 := kap_ge hcond.κ10
  have hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith only [hcond.κ10, this]
  have hκ' : 0 ≤ 4 * κ + 1 := by linarith only [hκ1]
  have h1κ : 1 ≤ κ := by linarith only [hκ1]
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hα0 := alpG_nonneg (N := N) hc.1.le ((S.L : ℝ) ^ S.mM)
  have hγ := F.γf_pos
  have z₁ : Z₁ ⊆ Z := by rw [h.hZ]; exact Finset.subset_union_left
  have z₂ : Z₂ ⊆ Z := by rw [h.hZ]; exact Finset.subset_union_right
  obtain ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, ht1, hall⟩ := A.forms_all hc hκ' hcond.κM hcond.exp hU hSb
  -- the hypotheses for the three centres
  have hpar : ∀ {Y' : Finset (scaleGrid S n).Idx} {Z' : Finset (scaleGrid S (n + 1)).Idx}, coarseSet S hj Y' ⊆ Z' → Z' ⊆ Z →
      A.Par Y' Z' (A.ext0 Y' Z' s) (pt hG U w) (4 * κ + 1) := fun h1 h2 => by
    have h3 := (hw.mono h2) 1 (by rw [norm_one]; exact ht1.le)
    rw [mixW_one] at h3
    exact par_ext h1 hκ' hcond.κM hs h3
  have p := hpar h.hW subset_rfl
  have p₁ := hpar h.h₁ z₁
  have p₂ := hpar h.h₂ z₂
  obtain ⟨hQ, -, -⟩ := hall Y Z p.hW _ p.hs0 p.hs w hw
  obtain ⟨hQ₁, hB₁, hB₁'⟩ := hall _ Z₁ p₁.hW _ p₁.hs0 p₁.hs w (hw.mono z₁)
  obtain ⟨hQ₂, hB₂, hB₂'⟩ := hall _ Z₂ p₂.hW _ p₂.hs0 p₂.hs w (hw.mono z₂)
  -- the integrands
  have m₁ := A.fld_meas (Sb := Sb) (Z := d.Z0 𝔊₁ D₁ P₁) (d.actTerm_meas hcond.t0 𝔊₁ hl hD₁ (d.cutF_factor hcond.t0 hg₂ 𝔊₁ D₁ P₁))
  have m₂ := A.fld_meas (Sb := Sb) (Z := d.Z0 𝔊₂ D₂ P₂) (d.actTerm_meas hcond.t0 𝔊₂ hl hD₂ (d.cutF_factor hcond.t0 hg₂ 𝔊₂ D₂ P₂))
  have g₁ := A.fld_grow (Sb := Sb) (Z := d.Z0 𝔊₁ D₁ P₁) hα0
    (actTerm_grow A d hc hκ h1κ hcond.εV0 hcond.t0 hcond.εA hD₁ hl (d.cutF_factor hcond.t0 hg₂ 𝔊₁ D₁ P₁))
  have g₂ := A.fld_grow (Sb := Sb) (Z := d.Z0 𝔊₂ D₂ P₂) hα0
    (actTerm_grow A d hc hκ h1κ hcond.εV0 hcond.t0 hcond.εA hD₂ hl (d.cutF_factor hcond.t0 hg₂ 𝔊₂ D₂ P₂))
  -- the coordinates
  have hS := fun b : Bd S n => h.S₀_iff (Sb := Sb) A.side_ge h.hY subset_rfl subset_rfl b
  have hR : ∀ c, c ∈ A.u₀ Sb Y ↔ c ∈ A.u₀ Sb (d.Z0 𝔊₁ D₁ P₁) ∨ c ∈ A.u₀ Sb (d.Z0 𝔊₂ D₂ P₂) := fun c => by
    constructor
    · rintro ⟨b, hb, h2⟩
      exact ((hS b).1 hb).imp (fun h3 => ⟨b, h3, h2⟩) fun h3 => ⟨b, h3, h2⟩
    · rintro (⟨b, hb, h2⟩ | ⟨b, hb, h2⟩)
      · exact ⟨b, (hS b).2 (Or.inl hb), h2⟩
      · exact ⟨b, (hS b).2 (Or.inr hb), h2⟩
  have hd : ∀ c ∈ A.u₀ Sb (d.Z0 𝔊₁ D₁ P₁), c ∉ A.u₀ Sb (d.Z0 𝔊₂ D₂ P₂) := fun c h1 h2 =>
    ins_disj h.sep (ins_u₀ h.h₁ h1) (ins_u₀ h.h₂ h2)
  obtain ⟨e, he1, he2⟩ : ∃ e : Cix hG (A.u₀ Sb (d.Z0 𝔊₁ D₁ P₁)) ⊕ Cix hG (A.u₀ Sb (d.Z0 𝔊₂ D₂ P₂)) ≃ Cix hG (A.u₀ Sb Y),
      (∀ i, (e (Sum.inl i)).1.1 = i.1.1 ∧ (e (Sum.inl i)).2 = i.2) ∧ ∀ i, (e (Sum.inr i)).1.1 = i.1.1 ∧ (e (Sum.inr i)).2 = i.2 :=
    ⟨cixE hG hR hd, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have hprod : (fun x : Cix hG (A.u₀ Sb Y) → ℝ =>
      d.actTerm (𝔊₁ ∪ 𝔊₂) l (D₁ ∪ D₂) (d.cutF (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂)) (A.fld Sb Y x)) = fun x =>
      d.actTerm 𝔊₁ l D₁ (d.cutF 𝔊₁ D₁ P₁) (A.fld Sb (d.Z0 𝔊₁ D₁ P₁) fun i => x (e (Sum.inl i))) *
        d.actTerm 𝔊₂ l D₂ (d.cutF 𝔊₂ D₂ P₂) (A.fld Sb (d.Z0 𝔊₂ D₂ P₂) fun i => x (e (Sum.inr i))) := funext fun x => by
    refine d.actTerm_mul A.side_ge h h𝔊 (fun X hX => Conn.nonempty (hD₁ X hX).1) hP₁ hP₂ l (fun b hb => ?_) fun b hb => ?_
    · exact fld_part x _ (fun i i' h1 h2 => congrArg x (Prod.ext (Subtype.ext ((he1 i).1.trans h1.symm)) ((he1 i).2.trans h2.symm)))
        (fun b hb => (hS b).2 (Or.inl hb)) hb
    · exact fld_part x _ (fun i i' h1 h2 => congrArg x (Prod.ext (Subtype.ext ((he2 i).1.trans h1.symm)) ((he2 i).2.trans h2.symm)))
        (fun b hb => (hS b).2 (Or.inr hb)) hb
  unfold ActStep.fDP ActStep.fI
  rw [hprod]
  exact gauss_fact e (fun i j => Qs_part h hSb p p₁ (he1 i) (he1 j)) (fun i j => Qs_part h.symm hSb p p₂ (he2 i) (he2 j))
    (fun i j => (Qs_cross h hSb p ((he1 i).1 ▸ i.1.2) ((he2 j).1 ▸ j.1.2)).1)
    (fun i j => (Qs_cross h hSb p ((he1 j).1 ▸ j.1.2) ((he2 i).1 ▸ i.1.2)).2)
    hQ.mem hQ₁ hQ₂ (by linarith only [hγ]) hα0 hα hη0 m₁ m₂ g₁ g₂ (fun i j => Bs_part h hSb p p₁ (he1 i) j)
    (fun i j => Bs_part h.symm hSb p p₂ (he2 i) j) {j | A.Ins Z₁ j.1.1} (fun i j hj' => Bs_zero hSb p₁ i hj')
    (fun i j hj' => Bs_zero hSb p₂ i fun h' => ins_disj h.sep hj' h') hB₁ hB₁' hB₂ hB₂' hτ hτ4

include hc hcond hU hSb h h𝔊 hD₁ hD₂ hP₁ hP₂ in
/-- **The term of the pair `(𝐃¹ ∪ 𝐃², P¹ ∪ P²)`** of an activity, with the derivatives and the integrals in the parameters. -/
theorem fPair_term_mul [FiniteDimensional ℂ Pr] (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
    (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) (hY : Y = d.Z0 (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂)) {l : Pr} (hl : l ∈ 𝓛) :
    ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂)))
        (A.fPair d (𝔊₁ ∪ 𝔊₂) Z (d.cutF (𝔊₁ ∪ 𝔊₂)) (fun _ _ _ => 0) (pt hG U (w l)) l (D₁ ∪ D₂) (P₁ ∪ P₂)) 0 =
      ParamExp.term Finset.univ.toList (Z₁ \ coarseSet S hj (d.Z0 𝔊₁ D₁ P₁))
          (A.fPair d 𝔊₁ Z₁ (d.cutF 𝔊₁) (fun _ _ _ => 0) (pt hG U (w l)) l D₁ P₁) 0 *
        ParamExp.term Finset.univ.toList (Z₂ \ coarseSet S hj (d.Z0 𝔊₂ D₂ P₂))
          (A.fPair d 𝔊₂ Z₂ (d.cutF 𝔊₂) (fun _ _ _ => 0) (pt hG U (w l)) l D₂ P₂) 0 := by
  subst hY
  have hκ1 := kap_ge hcond.κ10
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have z₁ : Z₁ ⊆ Z := by rw [h.hZ]; exact Finset.subset_union_left
  have z₂ : Z₂ ⊆ Z := by rw [h.hZ]; exact Finset.subset_union_right
  -- the holomorphy in the parameters
  have han : ∀ {𝔊' : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} {Z' : Finset (scaleGrid S (n + 1)).Idx},
      (∀ X ∈ D, Meets Λ X) → coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z' → Z' ⊆ Z → ∀ p : (scaleGrid S (n + 1)).Idx → ℂ,
      (∀ C, ‖p C‖ < Real.exp (4 * κ + 1)) →
      AnalyticAt ℂ (A.fPair d 𝔊' Z' (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) p := fun {𝔊' D P Z'} hD hsub hZ' p hp => by
    have h0 : nsq (reV (0 : Cix hG (A.u₀ Sb (d.Z0 𝔊' D P)) → ℂ)) + nsq (imV (0 : Cix hG (A.u₀ Sb (d.Z0 𝔊' D P)) → ℂ)) = 0 := by
      simp [nsq, reV, imV]
    have h1 := (actHc_term A d hc hcond hU hSb h𝓛 hw (fun l hl => (hadm l hl).mono hZ') hD (𝔠 := d.cutF 𝔊')
      (r := fun _ _ _ => 0) (d.cutF_factor hcond.t0 hg₂ 𝔊' D P) hsub (ϱ := 0) (fun _ _ => h0.le) fun _ => analyticOnNhd_const).2
      (p, l) ⟨fun C _ _ => hp C, hl⟩
    exact AnalyticAt.comp (g := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
      A.fPair d 𝔊' Z' (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w p.2)) p.2 D P p.1)
      (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l)) h1 (analyticAt_id.prod analyticAt_const)
  have hD : ∀ X ∈ D₁ ∪ D₂, Meets Λ X := fun X hX => (Finset.mem_union.1 hX).elim (hD₁ X) (hD₂ X)
  have hdZ := disj_of_sep h.sep
  -- the variables
  have hσ : Z \ coarseSet S hj (d.Z0 (𝔊₁ ∪ 𝔊₂) (D₁ ∪ D₂) (P₁ ∪ P₂)) =
      Z₁ \ coarseSet S hj (d.Z0 𝔊₁ D₁ P₁) ∪ Z₂ \ coarseSet S hj (d.Z0 𝔊₂ D₂ P₂) := by
    rw [h.hY, coarseSet_union, h.hZ]
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, h2, fun h3 => hdZ C h1 (h.h₂ h3)⟩
      · exact ⟨Or.inr h1, fun h3 => hdZ C (h.h₁ h3) h1, h2⟩
  have hinv : ∀ {𝔊' : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} {Z' : Finset (scaleGrid S (n + 1)).Idx}
      {Δ : (scaleGrid S (n + 1)).Idx}, Δ ∉ Z' →
      ParamExp.Inv Δ (A.fPair d 𝔊' Z' (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) := fun {𝔊' D P Z' Δ} hΔ q z => by
    have e : A.ext0 (d.Z0 𝔊' D P) Z' (q + z • Pi.single Δ 1) = A.ext0 (d.Z0 𝔊' D P) Z' q := by
      funext C
      unfold ActStep.ext0
      split_ifs with hC'
      · have : C ≠ Δ := fun h' => hΔ (h' ▸ hC'.1)
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne this, smul_zero, add_zero]
      · rfl
    unfold ActStep.fPair
    rw [e]
  rw [hσ]
  refine ParamExp.term_mul _ (Finset.disjoint_left.2 fun C h1 h2 => hdZ C (Finset.mem_sdiff.1 h1).1 (Finset.mem_sdiff.1 h2).1)
    (R := Real.exp (4 * κ + 1)) (Real.one_lt_exp_iff.2 (by linarith only [hκ1])) (han hD h.hW subset_rfl) (han hD₁ h.h₁ z₁)
    (han hD₂ h.h₂ z₂) (fun p hp _ => ?_) (fun Δ hΔ => hinv fun h' => hdZ Δ h' (Finset.mem_sdiff.1 hΔ).1)
    fun Δ hΔ => hinv fun h' => hdZ Δ (Finset.mem_sdiff.1 hΔ).1 h'
  exact fDP_mul A d hc hcond hU hSb h h𝔊 hD₁ hD₂ hP₁ hP₂ (hadm l hl) hl fun C => (hp C).le

end Integral

end WalkFamilies
end CoreLean

end
