module

public import CoreLean.WilsonLoop.Core.BoundaryGeometry
public import CoreLean.WilsonLoop.Core.MeanBounds
public import CoreLean.WilsonLoop.Core.TailData
public import CoreLean.WilsonLoop.Core.MeanGauge

@[expose] public section

/-!
# The terms of the inner integral at a pair

`prop:inner-pairs` (Core, `BALABAN_CORE.tex`). The data consists of the cut-offs of the sets `{‖X‖ < t}`, of the potentials
`𝐕°(Y; A^{in}) + 𝐕^t(Y; A^{in}, A^{out})`, and of the localised mean `ã`, for the polymers in a union `X` of cubes of `π_{n+1}`.

* `potData`: data without marked factors with these cut-offs and given potentials.
* `ActStep.actIn`: the bonds in `X` at which the mean reads the outer field; at the others the mean vanishes, `localMean_eq_zero`;
* `ActStep.meanFd`: the mean as a function on the bonds in `X`; `ActStep.IsInnerSystem`: the hypotheses of the proposition;
  `ActStep.norm_localMean_third`: the bound `‖ã‖ ≤ ⅓t`; `ActStep.IsInnerSystem.isMean`, `ActStep.innerData`: part (i).
* `ActStep.innerE`: the function `𝖤^ã(X; q, A^{out})`; `ActStep.innerE_holo`: part (ii); `ActStep.innerE_gauge`: parts (iii), (iv), and (v).
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid
open CoreLean.WilsonLoop (cubeSet)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}

/-- **The data with the cut-offs of the sets `{‖X‖ < t}`** and given potentials, without marked factors. -/
def potData {κ E₀ ε t : ℝ} (ht : 0 < t) {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ}
    (hV : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) V) : FluctData G S n Λ Sb 𝓛 ℂ Empty κ E₀ ε (5 / 3 * t) where
  χ := fun _ X => if ‖X‖ < t then 1 else 0
  χ_meas := fun _ => Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const measurable_const
  χ_nonneg := fun _ X => by split_ifs <;> norm_num
  χ_le := fun _ X => by split_ifs <;> norm_num
  χ_one := fun _ X _ h => ite_eq_left (by linarith only [h, ht])
  χ_zero := fun _ X _ h => ite_eq_right (by linarith only [h, ht])
  V := V
  V_meas := hV.meas
  V_holo := hV.holo
  V_bd := hV.bd
  D := Empty.elim
  D_ne := fun g => g.elim
  D_sub := fun g => g.elim
  X := fun g => g.elim
  X_meas := fun g => g.elim
  X_holo := fun g => g.elim
  Xs := Empty.elim
  X_bd := fun g => g.elim

omit [NeZero N] in
theorem cutOne_potData {κ E₀ ε t : ℝ} (ht : 0 < t) {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ}
    (hV : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) V) : CutOne (potData ht hV) := fun _ _ _ => rfl

/-- The bonds of `S` with both ends in `X`. -/
def bdsIn (Sb : Set (Bd S n)) (X : Finset (scaleGrid S (n + 1)).Idx) : Set (Bd S n) :=
  {b | b ∈ Sb ∧ levelPoint S n b.2 ∈ gset S (n + 1) X ∧ levelPoint S n (b.2 + unit _ b.1) ∈ gset S (n + 1) X}

omit [NeZero N] in
/-- The sum over the walks of a product whose second factor starts with an operator `R` does not change when `R` is applied to the argument first, if `R² = R` there. -/
theorem nearSum_comp_idem {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR' : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR' ΩD}
    {RW : ℕ} {I I' : Type*} {ω : I → RWalk hD RW} {ω' : I' → RWalk hD RW}
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (K : I → Quad T N → E₂ →L[ℂ] E₃) (K' : I' → Quad T N → E₁ →L[ℂ] E₂) {R : E₁ →L[ℂ] E₁} {f : E₁} (hR : R (R f) = R f) {r : ℝ}
    {y : Site (SequenceAverages.N0 T)} {Φ : Quad T N} :
    nearSum r (prodW ω ω') (prodK (ω := ω) (ω' := ω') K fun ι Φ => (K' ι Φ).comp R) y Φ (R f) =
      nearSum r (prodW ω ω') (prodK (ω := ω) (ω' := ω') K fun ι Φ => (K' ι Φ).comp R) y Φ f :=
  tsum_congr fun ι => congrArg (fun g => K ι.1.1.1 Φ (K' ι.1.1.2 Φ g)) hR

namespace ActStep

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {r : ℝ}

/-- A function on the bonds of the layers, as a function on the bonds of the lattice of the scale `n`. -/
def unl (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (g : LBond (TT) → Mat) : Fd N S n := fun μ y =>
  ∑ c : LBond (TT), if key S n (μ, y) = c.1 then g c else 0

theorem unl_of_key (g : LBond (TT) → Mat) {b : Bd S n} {c : LBond (TT)} (h : key S n b = c.1) : A.unl g b.1 b.2 = g c := by
  unfold unl
  rw [Finset.sum_eq_single c (fun c' _ hc' => ite_eq_right fun h' => hc' (Subtype.ext (h'.symm.trans h)))
    (fun h' => absurd (Finset.mem_univ c) h')]
  exact ite_eq_left h

/-- The mean reads the outer field at the outer bonds only. -/
theorem localMean_restr (Φ : Quad (TT) N) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    A.localMean Sb r Φ (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) f) c = A.localMean Sb r Φ f c :=
  congrFun (nearSum_comp_idem (ω := A.ωI Sb) (ω' := A.ωΓ (bStarO S n)) (r := r) (y := cm c) (Φ := Φ)
    (fun ι Φ => (restrBonds (ulpS S mw hmw hC Sb)).comp ((A.KI Sb ι Φ).comp (restrBonds (ulpS S mw hmw hC Sb)))) (A.KΓ (bStarO S n))
    (R := restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb))) (restr_twice _ f)) c

/-- **The localised mean vanishes** at a bond near which the outer field vanishes at the outer bonds. -/
theorem localMean_eq_zero (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {c : LBond (TT)} {Φ : Quad (TT) N}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ)
    {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ c' ∈ ulpS S mw hmw hC (bStarO S n \ Sb), cm c' ∈ nearSet r F.RW (cm c) → f c' = 0) :
    A.localMean Sb r Φ f c = 0 := by
  rw [← A.localMean_restr, A.localMean_congr hγr hSb (A.r1_of (by linarith only [F.δI_pos])) hΦ ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ (f' := 0) fun c' hc' => ?_]
  · unfold localMean nearSum
    simp only [map_zero, tsum_zero, Pi.zero_apply]
  · rw [restr_apply]
    split_ifs with h
    · exact hf c' h hc'.1
    · rfl

variable (Sb r) in
/-- **The bonds of `S` in `X` at which the mean reads the outer field**: those `b` for which an outer bond has its first end in `X_r(b)`. At the others the mean vanishes, and
the pair is not asked to be admissible on `X_r(b)`, which need not lie in the support of a boundary term (Core, the remark after `def:other-terms`). -/
def actIn (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (X : Finset (scaleGrid S (n + 1)).Idx) : Set (Bd S n) :=
  {b | b ∈ bdsIn Sb X ∧ ∃ c : LBond (TT), key S n b = c.1 ∧ ∃ c' ∈ ulpS S mw hmw hC (bStarO S n \ Sb), cm c' ∈ nearSet r F.RW (cm c)}

variable (Sb r) in
/-- **The mean `ã`** at the bonds of `S` in `X` at which it reads the outer field, extended by zero. -/
def meanFd (X : Finset (scaleGrid S (n + 1)).Idx) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) : Fd N S n := fun μ y =>
  if (μ, y) ∈ A.actIn Sb r X then A.unl (A.localMean Sb r Φ f) μ y else 0

/-- At a bond of `S` in `X` at which it reads the outer field the mean is the value of `ã` at a bond of the layers, and at the others it vanishes. -/
theorem meanFd_cases (hSb : Sb ⊆ bStarO S n) (X : Finset (scaleGrid S (n + 1)).Idx) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) (b : Bd S n) :
    (b ∈ A.actIn Sb r X ∧ ∃ c : LBond (TT), key S n b = c.1 ∧ A.meanFd Sb r X Φ f b.1 b.2 = A.localMean Sb r Φ f c) ∨
      (b ∉ A.actIn Sb r X ∧ A.meanFd Sb r X Φ f b.1 b.2 = 0) := by
  by_cases hb : b ∈ A.actIn Sb r X
  · have hL : SequenceIndex.IsLayerBond (TT) (key S n b) := isLayerBond_bO (by omega) (hSb hb.1.1).1
    exact Or.inl ⟨hb, ⟨_, hL⟩, rfl, (ite_eq_left hb).trans (A.unl_of_key _ rfl)⟩
  · exact Or.inr ⟨hb, ite_eq_right hb⟩

variable (Sb r) in
/-- **The hypotheses of `prop:inner-pairs`** on the quadruples `q(λ)` and the outer fields `A^{out}(λ)`: they depend holomorphically on `λ`, the
quadruples are of the case (b) on `X` and admissible on the sets `X_r(b)` of the bonds `b` in `X` at which the mean reads the outer field, and the mean satisfies `‖ã‖ ≤ ⅓t` and
`‖Im ã‖ ≤ η`. -/
structure IsInnerSystem (X : Finset (scaleGrid S (n + 1)).Idx) (𝓛 : Set Pr) (CA t T₂ η : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (w : Pr → QuadCoord hG (S := TT)) (f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ) : Prop where
  isOpen : IsOpen 𝓛
  U_mem : ∀ μ x, U μ x ∈ G.carrier
  w_holo : AnalyticOnNhd ℂ w 𝓛
  f_holo : AnalyticOnNhd ℂ f 𝓛
  f_lie : ∀ l ∈ 𝓛, ∀ c, f l c ∈ G.lieC
  f_le : ∀ l ∈ 𝓛, ∀ c, ‖f l c‖ ≤ T₂
  adm : ∀ l ∈ 𝓛, A.AdmT X CA U (w l)
  adm_mean : ∀ l ∈ 𝓛, ∀ b ∈ A.actIn Sb r X, ∀ c : LBond (TT), key S n b = c.1 →
    Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) (pt hG U (w l))
  mean_le : ∀ l ∈ 𝓛, ∀ b ∈ A.actIn Sb r X, ∀ c : LBond (TT), key S n b = c.1 → ‖A.localMean Sb r (pt hG U (w l)) (f l) c‖ ≤ 1 / 3 * t
  im_le : ∀ l ∈ 𝓛, ∀ b ∈ A.actIn Sb r X, ∀ c : LBond (TT), key S n b = c.1 →
    ‖A.localMean Sb r (pt hG U (w l)) (f l) c - (A.localMean Sb r (pt hG U (w l)) (f l) c)ᴴ‖ ≤ 2 * η

/-- **The bound `‖ã(b)‖ ≤ ⅓t`** in `prop:inner-pairs`(i): the outer field is `A^{out}_0 + ζ`, where `A^{out}_0` is at most `t₁` near `b` and `t₂`
everywhere, and `ζ` is at most `r₁` near `b` and `r₂` everywhere. -/
theorem norm_localMean_third (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {Φ : Quad (TT) N} {c : LBond (TT)}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ)
    {f₀ ζ : LBond (TT) → Matrix (Fin N) (Fin N) ℂ} {t t₁ t₂ r₁ r₂ D : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h1 : ∀ c' ∈ ulpS S mw hmw hC (bStarO S n \ Sb), (TT).dF (cm c) (cm c') < D → ‖f₀ c'‖ ≤ t₁ ∧ ‖ζ c'‖ ≤ r₁)
    (h2 : ∀ c' ∈ ulpS S mw hmw hC (bStarO S n \ Sb), ‖f₀ c'‖ ≤ t₂ ∧ ‖ζ c'‖ ≤ r₂)
    (hf₀ : F.meanBd (TT) CD * (t₁ + Real.exp (-(F.δI / 8 * D)) * t₂) ≤ 1 / 4 * t)
    (hζ : F.meanBd (TT) CD * (r₁ + Real.exp (-(F.δI / 8 * D)) * r₂) ≤ 1 / 12 * t) :
    ‖A.localMean Sb r Φ (f₀ + ζ) c‖ ≤ 1 / 3 * t := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have e : A.localMean Sb r Φ (f₀ + ζ) c = A.localMean Sb r Φ f₀ c + A.localMean Sb r Φ ζ c :=
    (A.localMean_hasSum hγr hSb hr1 hΦ _).unique (((A.localMean_hasSum hγr hSb hr1 hΦ f₀).add
      (A.localMean_hasSum hγr hSb hr1 hΦ ζ)).congr_fun fun ι => congrFun (map_add (A.meanK Sb ι.1 Φ) f₀ ζ) c)
  have a1 := A.norm_localMean_le hγr hSb ht₁ ht₂ (fun c' hc' hd => (h1 c' hc' hd).1) (fun c' hc' => (h2 c' hc').1) hΦ
  have a2 := A.norm_localMean_le hγr hSb hr₁ hr₂ (fun c' hc' hd => (h1 c' hc' hd).2) (fun c' hc' => (h2 c' hc').2) hΦ
  rw [e]
  linarith only [norm_add_le (A.localMean Sb r Φ f₀ c) (A.localMean Sb r Φ ζ c), a1, a2, hf₀, hζ]

variable {A} {X : Finset (scaleGrid S (n + 1)).Idx} {CA t T₂ η : ℝ} {U : Config N (SequenceAverages.N0 (TT))}
  {w : Pr → QuadCoord hG (S := TT)} {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- The quadruples are admissible on the interior of `X`. -/
theorem IsInnerSystem.adm_one (h : A.IsInnerSystem Sb r X 𝓛 CA t T₂ η U w f) (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) {l : Pr} (hl : l ∈ 𝓛) :
    Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm X) (pt hG U (w l)) := by
  have := h.adm l hl 1 (by rw [norm_one]; exact hCA)
  rwa [mixW_one] at this

/-- **`prop:inner-pairs`(i)**: the function `ã` is a mean. -/
theorem IsInnerSystem.isMean (h : A.IsInnerSystem Sb r X 𝓛 CA t T₂ η U w f) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (ht : 0 ≤ t) (hη : 0 ≤ η) :
    IsMean G 𝓛 t η (fun l => A.meanFd Sb r X (pt hG U (w l)) (f l))
      (fun l κ y => (1 / 2 : ℂ) • (A.meanFd Sb r X (pt hG U (w l)) (f l) κ y + (A.meanFd Sb r X (pt hG U (w l)) (f l) κ y)ᴴ))
      fun l κ y => (-(Complex.I / 2)) • (A.meanFd Sb r X (pt hG U (w l)) (f l) κ y - (A.meanFd Sb r X (pt hG U (w l)) (f l) κ y)ᴴ) := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have hval : ∀ l ∈ 𝓛, ∀ κ y, A.meanFd Sb r X (pt hG U (w l)) (f l) κ y ∈ G.lieC ∧ ‖A.meanFd Sb r X (pt hG U (w l)) (f l) κ y‖ ≤ 1 / 3 * t ∧
      ‖A.meanFd Sb r X (pt hG U (w l)) (f l) κ y - (A.meanFd Sb r X (pt hG U (w l)) (f l) κ y)ᴴ‖ ≤ 2 * η := fun l hl κ y => by
    rcases A.meanFd_cases (r := r) hSb X (pt hG U (w l)) (f l) (κ, y) with ⟨hb, c, hc, e⟩ | ⟨-, e⟩
    · rw [show A.meanFd Sb r X (pt hG U (w l)) (f l) κ y = _ from e]
      exact ⟨(A.localMean_mem hγr hSb hr1 (h.adm_mean l hl _ hb c hc)).1 (h.f_lie l hl), h.mean_le l hl _ hb c hc, h.im_le l hl _ hb c hc⟩
    · rw [show A.meanFd Sb r X (pt hG U (w l)) (f l) κ y = _ from e]
      refine ⟨G.lie_subset_lieC G.zero_mem_lie, ?_, ?_⟩
      · rw [norm_zero]; positivity
      · rw [Matrix.conjTranspose_zero, sub_zero, norm_zero]; positivity
  have hlie : ∀ (z : ℂ) (Y : Mat), Y ∈ G.lieC → z • Y ∈ G.lieC := fun z Y hY => (G.lieCSubmodule hG).smul_mem z hY
  have hdec : ∀ Y : Mat, Y = (1 / 2 : ℂ) • (Y + Yᴴ) + Complex.I • ((-(Complex.I / 2)) • (Y - Yᴴ)) := fun Y => by
    rw [smul_smul, show Complex.I * -(Complex.I / 2) = 1 / 2 by linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add,
      add_add_sub_cancel, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨fun l _ => ?_, fun l hl κ y => ?_, fun l hl κ y => ?_, fun l hl κ y => ?_, fun l hl κ y => ?_, fun κ y l hl => ?_⟩
  · exact funext fun κ => funext fun y => hdec _
  · obtain ⟨h1, -, -⟩ := hval l hl κ y
    refine GaugeGroup.mem_lie_iff.2 ⟨hlie _ _ ((G.lieCSubmodule hG).add_mem h1 (GaugeGroup.conjTranspose_mem_lieC h1)), ?_⟩
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    norm_num
  · obtain ⟨h1, -, -⟩ := hval l hl κ y
    refine GaugeGroup.mem_lie_iff.2 ⟨hlie _ _ ((G.lieCSubmodule hG).sub_mem h1 (GaugeGroup.conjTranspose_mem_lieC h1)), ?_⟩
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, ← neg_sub, smul_neg, ← neg_smul]
    refine congrArg (· • _) ?_
    simp [neg_div]
  · obtain ⟨-, h2, -⟩ := hval l hl κ y
    have h3 := norm_add_le (A.meanFd Sb r X (pt hG U (w l)) (f l) κ y) (A.meanFd Sb r X (pt hG U (w l)) (f l) κ y)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h3
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith only [h2, h3]
  · obtain ⟨-, -, h3⟩ := hval l hl κ y
    rw [norm_smul, show ‖-(Complex.I / 2)‖ = 1 / 2 by rw [norm_neg, norm_div, Complex.norm_I]; norm_num]
    linarith only [h3]
  · rcases A.meanFd_cases (r := r) hSb X (pt hG U (w l)) (f l) (κ, y) with ⟨hb, c, hc, -⟩ | ⟨hb, -⟩
    · refine (A.localMean_analytic hγr hSb (h.w_holo l hl) (h.f_holo l hl) (c := c) (r := r)
        (Filter.eventually_of_mem (h.isOpen.mem_nhds hl) fun l' hl' => h.adm_mean l' hl' _ hb c hc)).congr (Filter.Eventually.of_forall fun l' => ?_)
      exact ((ite_eq_left hb).trans (A.unl_of_key _ hc)).symm
    · exact analyticAt_const.congr (Filter.Eventually.of_forall fun l' => (ite_eq_right hb).symm)

/-! ### The potentials with the tail -/

variable (A) (Sb r) in
/-- **The potentials `𝐕°(Y; A^{in}) + 𝐕^t(Y; A^{in}, A^{out})`**. -/
def innerV (X : Finset (scaleGrid S (n + 1)).Idx) (U : Config N (SequenceAverages.N0 (TT))) (w : Pr → QuadCoord hG (S := TT))
    (f : Pr → LBond (TT) → Mat) (V₀ : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ) (Y : Finset (scaleGrid S n).Idx) (l : Pr) (B : Fd N S n) : ℂ :=
  V₀ Y l B + A.tailV Sb r X U w f Y l B

/-- **`prop:inner-pairs`(i)**: the potentials have the form and the bounds of `def:fluctuation-data`(ii) with the constants
`(κ, E₀, ε°_V + ε^t_V)`. -/
theorem IsInnerSystem.isPot (h : A.IsInnerSystem Sb r X 𝓛 CA t T₂ η U w f) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) {κ E₀ ε₀ : ℝ} {V₀ : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ}
    (hV : IsPot G Λ Sb 𝓛 κ E₀ ε₀ (5 / 3 * t) V₀) (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hE₀ : 1 ≤ E₀)
    (ht : 0 ≤ t) (hT₂ : 0 ≤ T₂) :
    IsPot G Λ Sb 𝓛 κ E₀ (ε₀ + F.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ r t T₂) (5 / 3 * t) (A.innerV Sb r X U w f V₀) := by
  obtain ⟨h1, h2, h3⟩ := A.tailV_isPot (Λ := Λ) (r := r) hγr hSb h.isOpen h.w_holo h.f_holo (fun l hl => h.adm_one hCA hl) hκ hκM hE₀ ht hT₂ h.f_le
  exact isPot_add_of_zero hV (A.tailEps_nonneg hγr hSb (by positivity) ht hT₂) h1 h2 h3

variable (A) (Sb r) in
/-- **The function `𝖤^ã(X'; q, A^{out})`** (`prop:inner-pairs`(ii)): the term of the logarithm for the data with the tail and with the mean `ã`. -/
def innerE (X : Finset (scaleGrid S (n + 1)).Idx) (U : Config N (SequenceAverages.N0 (TT))) (w : Pr → QuadCoord hG (S := TT))
    (f : Pr → LBond (TT) → Mat) {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} {κ E₀ ε t : ℝ} (ht : 0 < t)
    (hP : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) V) (l : Pr) (X' : Finset (scaleGrid S (n + 1)).Idx) : ℂ :=
  A.Em (potData ht hP) (fun l => A.meanFd Sb r X (pt hG U (w l)) (f l)) (pt hG U (w l)) l X'

/-- **`prop:inner-pairs`(ii)**: the function is holomorphic in the parameter, with the bound of `prop:mean-integral`(iii). -/
theorem IsInnerSystem.innerE_holo [FiniteDimensional ℂ Pr] (h : A.IsInnerSystem Sb r X 𝓛 CA t T₂ η U w f) (hγr : 0 ≤ F.γr)
    (hSb : Sb ⊆ bStarO S n) {cA Cr κ E₀ ε εV' : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
    {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (ht : 0 < t) (hη : 0 ≤ η) (hP : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) V)
    (hcond : ActCond F S cA CA κ εV' (4 / 3 * t))
    (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht hP).ShiftBd μ εV')
    (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤
      PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) :
    AnalyticOnNhd ℂ (fun l => A.innerE Sb r X U w f ht hP l X) 𝓛 ∧ ∀ l ∈ 𝓛, ‖A.innerE Sb r X U w f ht hP l X‖ ≤
      2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) *
        Real.exp (-(23 / 20 * κ * (scaleGrid S (n + 1)).d X ∅)) := by
  have hk := PolymerGrid.kappa2_nonneg
  have h1 := Em_holo A hc h.U_mem hSb h.isOpen h.w_holo (potData ht hP) (cutOne_potData ht hP) hcond hsh
    (h.isMean hγr hSb ht.le hη) hc.2.2.2.1 hθ (κr := 5 / 4 * κ) (by linarith only [hk, hκ₂]) (by linarith only [hk, hκ₂])
    (by rwa [show -3 * (5 / 4 * κ) = -(15 / 4 * κ) by ring]) h.adm
  refine ⟨h1.1, fun l hl => (h1.2 l hl).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) ?_)⟩
  · refine mul_le_mul_of_nonneg_right (by linarith only [hκ₂]) ?_
    rw [d_eq_size]; exact CoreLean.size_nonneg (N := (scaleGrid S (n + 1)).n) (gridSide_pos S S.mM (n + 1)) X
  · exact mul_nonneg (mul_nonneg (by norm_num) PolymerGrid.C7_pos.le) (epsHm_nonneg (E₀ := E₀) hc hcond _)

/-! ### The dependence on the data -/

variable (A) (Sb r) in
/-- **The set `X^{(r)}`**: the interior of `X` with the sets `X_r(b)` of the bonds `b` of `S` in `X` at which the mean reads the outer field. -/
def nearX (X : Finset (scaleGrid S (n + 1)).Idx) : Set (Site (SequenceAverages.N0 (TT))) :=
  A.Zm X ∪ {x | ∃ b ∈ A.actIn Sb r X, ∃ c : LBond (TT), key S n b = c.1 ∧ x ∈ nearSet r F.RW (cm c)}

theorem bdsIn_mono {X X' : Finset (scaleGrid S (n + 1)).Idx} (h : X' ⊆ X) : bdsIn Sb X' ⊆ bdsIn Sb X := fun _ hb =>
  ⟨hb.1, biUnion_subset_biUnion_left h hb.2.1, biUnion_subset_biUnion_left h hb.2.2⟩

theorem actIn_mono {X X' : Finset (scaleGrid S (n + 1)).Idx} (h : X' ⊆ X) : A.actIn Sb r X' ⊆ A.actIn Sb r X := fun _ hb => ⟨bdsIn_mono h hb.1, hb.2⟩

/-- The field `Ad_uB` as data. -/
theorem lif_AdF (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (B : Fd N S n) (c : LBond (TT)) :
    A.lif (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) c = Ad (u (cm c)) (A.lif B c) := by
  by_cases h : ∃ b : Bd S n, key S n b = c.1
  · obtain ⟨b, hk⟩ := h
    have h2 : cm c = SFCov.ups (hS S) S.mT S.k n b.2 := by
      show BlockFormDirichlet.LayerBump.initialFine (TT) c = _
      rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) c (congrArg (fun p => p.1) hk).symm,
        ← show levelPoint S n b.2 = c.1.2.1 from congrArg (fun p => p.2.1) hk]
      exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le b.2)
    rw [A.lif_of_key _ hk, A.lif_of_key _ hk, h2]
    rfl
  · have h0 : ∀ B' : Fd N S n, A.lif B' c = 0 := fun B' => Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => h ⟨b, hb⟩
    rw [h0, h0]; exact (map_zero (RelativeAverage.AdL _)).symm

/-- **`prop:inner-pairs`(iii), (iv), (v)**: the function `𝖤^ã(X')` is the same for two systems, formed with sets `X₁, X₂ ⊃ X'`, if on `X'^{(r)}` the
quadruple and the outer field of the first are the transforms by `u` of those of the second, and if the functions `𝐕°` of the domains `Y` with
`Y'_0 ⊂ X'` satisfy `𝐕°₁(Y; Ad_uA^{in}) = 𝐕°₂(Y; A^{in})`. For `u = 1` this is the dependence on the data on `X'^{(r)}` only, and with the whole torus
for `X₂` the equality with the terms at the background. -/
theorem innerE_gauge {Pr' : Type*} [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛' : Set Pr'} (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hle : G.carrier ≤ G.complexified) (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) {η' T₂' : ℝ} {X₁ X₂ X' : Finset (scaleGrid S (n + 1)).Idx}
    {U₂ : Config N (SequenceAverages.N0 (TT))} {w₂ : Pr' → QuadCoord hG (S := TT)} {f₂ : Pr' → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}
    (h₁ : A.IsInnerSystem Sb r X₁ 𝓛 CA t T₂ η U w f) (h₂ : A.IsInnerSystem Sb r X₂ 𝓛' CA t T₂' η' U₂ w₂ f₂) (hX₁ : X' ⊆ X₁) (hX₂ : X' ⊆ X₂)
    {κ E₀ ε : ℝ} (ht : 0 < t) {V₁ : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} {V₂ : Finset (scaleGrid S n).Idx → Pr' → Fd N S n → ℂ}
    (hP₁ : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV Sb r X₁ U w f V₁))
    (hP₂ : IsPot G Λ Sb 𝓛' κ E₀ ε (5 / 3 * t) (A.innerV Sb r X₂ U₂ w₂ f₂ V₂))
    {u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) {l₁ : Pr} (hl₁ : l₁ ∈ 𝓛) {l₂ : Pr'}
    (hl₂ : l₂ ∈ 𝓛') (hE : (pt hG U (w l₁)).EqOn ((pt hG U₂ (w₂ l₂)).gauge u) (A.nearX Sb r X'))
    (hf : ∀ c, cm c ∈ A.nearX Sb r X' → f l₁ c = Ad (u (cm c)) (f₂ l₂ c))
    (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t),
      V₁ Y l₁ (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = V₂ Y l₂ B) :
    A.innerE Sb r X₁ U w f ht hP₁ l₁ X' = A.innerE Sb r X₂ U₂ w₂ f₂ ht hP₂ l₂ X' := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have hq₁ := (h₁.adm_one hCA hl₁).mono (Zm_mono A hX₁)
  have hq₂ := (h₂.adm_one hCA hl₂).mono (Zm_mono A hX₂)
  refine A.Em_gauge hu hle hSb (by positivity) (potData ht hP₁) (potData ht hP₂) (fun b Y _ v hv => ?_) (fun Y hY hYX B hB => ?_) hq₂
    (sameOps_of_eqOn (hE.mono subset_union_left)) fun b hb h1 h2 => ?_
  · show (if ‖Ad v Y‖ < t then (1 : ℝ) else 0) = if ‖Y‖ < t then 1 else 0
    rw [GaugeGroup.opNorm_Ad hv]
  · have hYs := A.cubeSet_subset_Zm hYX
    have hsub : cubeSet A.cubes Y ⊆ A.nearX Sb r X' := hYs.trans subset_union_left
    show V₁ Y l₁ _ + A.tailV Sb r X₁ U w f Y l₁ _ = V₂ Y l₂ B + A.tailV Sb r X₂ U₂ w₂ f₂ Y l₂ B
    rw [hV Y hY.1 hYX B hB]
    refine congrArg (V₂ Y l₂ B + ·) ((ite_eq_left (hYX.trans hX₁)).trans (Eq.trans ?_ (ite_eq_left (hYX.trans hX₂)).symm))
    refine (A.tailPot_congr hγr hSb (hq₁.mono hYs) (hE.mono (Set.inter_subset_left.trans hsub)) (fun c _ => A.lif_AdF u B c) fun c hc => hf c (hsub hc.1)).trans ?_
    exact A.tailPot_gauge hγr hSb (hq₂.mono hYs) u (fun x => hle (hu x)) (admissible_QGamXT_gauge hG hle hu (hq₂.mono hYs)) _
  · by_cases hb' : b ∈ A.actIn Sb r X'
    swap
    · -- the mean reads no outer field at `b`
      have h0 : ∀ Z, b ∉ A.actIn Sb r Z := fun Z hZ => hb' ⟨⟨hb, h1, h2⟩, hZ.2⟩
      show A.meanFd Sb r X₂ _ _ b.1 b.2 ∈ G.lieC ∧ A.meanFd Sb r X₁ _ _ b.1 b.2 = Ad _ (A.meanFd Sb r X₂ _ _ b.1 b.2)
      rw [show A.meanFd Sb r X₂ (pt hG U₂ (w₂ l₂)) (f₂ l₂) b.1 b.2 = 0 from ite_eq_right (h0 X₂),
        show A.meanFd Sb r X₁ (pt hG U (w l₁)) (f l₁) b.1 b.2 = 0 from ite_eq_right (h0 X₁)]
      exact ⟨G.lie_subset_lieC G.zero_mem_lie, (map_zero (RelativeAverage.AdL _)).symm⟩
    rcases A.meanFd_cases (r := r) hSb X₂ (pt hG U₂ (w₂ l₂)) (f₂ l₂) b with ⟨hb₂, c, hc, e₂⟩ | ⟨hb₂, -⟩
    · have e₁ : A.meanFd Sb r X₁ (pt hG U (w l₁)) (f l₁) b.1 b.2 = A.localMean Sb r (pt hG U (w l₁)) (f l₁) c :=
        (ite_eq_left (actIn_mono hX₁ hb')).trans (A.unl_of_key _ hc)
      have a₁ := h₁.adm_mean l₁ hl₁ b (actIn_mono hX₁ hb') c hc
      have a₂ := h₂.adm_mean l₂ hl₂ b hb₂ c hc
      have hsub : nearSet r F.RW (cm c) ⊆ A.nearX Sb r X' := fun x hx => Or.inr ⟨b, hb', c, hc, hx⟩
      have h3 : cm c = SFCov.ups (hS S) S.mT S.k n b.2 := by
        show BlockFormDirichlet.LayerBump.initialFine (TT) c = _
        rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) c (congrArg (fun p => p.1) hc).symm,
          ← show levelPoint S n b.2 = c.1.2.1 from congrArg (fun p => p.2.1) hc]
        exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le b.2)
      show A.meanFd Sb r X₂ _ _ b.1 b.2 ∈ G.lieC ∧ A.meanFd Sb r X₁ _ _ b.1 b.2 = Ad _ (A.meanFd Sb r X₂ _ _ b.1 b.2)
      rw [e₁, e₂, ← h3]
      refine ⟨(A.localMean_mem hγr hSb hr1 a₂).1 (h₂.f_lie l₂ hl₂), ?_⟩
      exact (A.localMean_congr hγr hSb hr1 a₁ (hE.mono (Set.inter_subset_left.trans hsub)) fun c' hc' => hf c' (hsub hc'.1)).trans
        (A.localMean_gauge hγr hSb hr1 a₂ u (fun x => hle (hu x)) (admissible_QGamXT_gauge hG hle hu a₂) (f₂ l₂))
    · exact absurd (actIn_mono hX₂ hb') hb₂

end ActStep

end WalkFamilies
end CoreLean

end
