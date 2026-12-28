module

public import CoreLean.StepActBg
public import CoreLean.StepActBound
public import CoreLean.BlockInverseInst2
public import CoreLean.WilsonLoop.Core.WalkTails

@[expose] public section

/-!
# The localised mean of the inner fluctuation

`lem:localised-mean` (Core, `BALABAN_CORE.tex`). The mean `a = C^{(n)}(Λ)ΓA^{out}` of the inner field is a sum over walks; the walks which stay
within the weighted distance `r` of their first cube give the localised mean `ã`, and the rest `e = a - ã` is small.

* `ActStep.KI`: the real version of the family of the inverse of `Γ_S`; `ActStep.exists_inverse`: it is an expansion of the inverse.
* `ActStep.meanK`: the terms `K_ι = 1_{in} C_{ι₁} 1_{in} Γ_{ι₂} 1_{out}` of the linked pairs of indices; `ActStep.mean_family`: the family of (i).
* `ActStep.IsInnerMean`: `a` is the mean `C^{(n)}(Λ)ΓA^{out}`: it lives on the inner bonds and `Γ_{in}a = 1_{in}ΓA^{out}`.
* `ActStep.IsInnerMean.hasSum`: the family is an expansion of the mean; `ActStep.exists_isInnerMean`.
* `ActStep.localMean`: the localised mean `ã(b)`; `ActStep.IsInnerMean.norm_sub_localMean_le`: the bound (ii) of `e = a - ã`.
* `ActStep.localMean_congr`, `localMean_gauge`, `localMean_analyticAt`, `localMean_mem`: the part (iii). The set of the walks of `I_r` is
  infinite, a walk may repeat its cubes; the series converges by (W3).
* `localised_mean_split`: the identity (iv).
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The restrictions to sets of bonds -/

section Restrict

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
  {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
  {ω : I → RWalk hD RW} {b : I → ℝ} 
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

theorem blk_restr_le (R : Set (LBond S)) (U : Config N (SequenceAverages.N0 S)) (g : LBond S → Mat) (y : Bp S) :
    (dataKind (N := N) S).blk U (restrBonds R g) y ≤ 1 * (dataKind (N := N) S).blk U g y := by
  rw [one_mul]
  refine dataKind_blk_le S U _ y (fun c hc => ?_) (dataKind_blk_nonneg S U g y)
  rw [restr_apply]
  split_ifs
  · exact le_dataKind_blk S U g hc
  · rw [norm_zero]; exact dataKind_blk_nonneg S U g y

theorem restr_twice (R : Set (LBond S)) (g : LBond S → Mat) : restrBonds R (restrBonds R g) = restrBonds R g := by
  funext c; rw [restr_apply, restr_apply]; split_ifs <;> rfl

/-- A family of data followed by the restriction to a set of bonds. -/
theorem IsWalkFamily.restr_left (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (R : Set (LBond S)) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b fun ι Φ => (restrBonds R).comp (K ι Φ) :=
  (h.comp_left (restrBonds R) zero_le_one (blk_restr_le R) (dataKind_blk_nonneg S) fun u _ g => (restr_act R u g)).recast
    (one_mul _) rfl (fun _ => one_mul _) fun _ _ => rfl

/-- A family of data after the restriction to a set of bonds. -/
theorem IsWalkFamily.restr_right (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (R : Set (LBond S)) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b fun ι Φ => (K ι Φ).comp (restrBonds R) :=
  (h.comp_right (restrBonds R) zero_le_one (blk_restr_le R) (fun X f => funext fun c => by
    show (if _ then restrBonds R f c else 0) = restrBonds R _ c
    rw [restr_apply, restr_apply]
    show (if _ then (if _ then f c else 0) else 0) = if _ then (if _ then f c else 0) else 0
    split_ifs <;> rfl) fun u _ f => (restr_act R u f)).recast (one_mul _) rfl (fun _ => one_mul _) fun _ _ => rfl

omit [NeZero N] in
/-- A family whose terms are summable at a quadruple is an expansion of its sum. -/
theorem isWalkExpansion_tsum {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N} (h : Summable fun ι => K ι Φ) : IsWalkExpansion K Φ (∑' ι, K ι Φ) := fun f =>
  (ContinuousLinearMap.apply ℂ E₂ f).hasSum h.hasSum

/-- An expansion of an operator which is real on the data on `R` gives an expansion of its real version, with the same values at the data
with values in `𝔤^c`. -/
theorem exists_real_expansion {hG : G.LieInput} (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b (realD K hG)) {Φ : Quad S N} (hadm : Admissible hD RW 𝔔 Set.univ Φ)
    (hΦ : Φ.conj = Φ) {Kop : (LBond S → Mat) →L[ℂ] (LBond S → Mat)} (hexp : IsWalkExpansion K Φ Kop) {R : Set (LBond S)}
    (hres : ∀ f, Kop (restrBonds R f) = Kop f) (hreal : ∀ μ ∈ realOn hG R, ∀ c, Kop μ c ∈ G.lie) :
    ∃ Kr, IsWalkExpansion (realD K hG) Φ Kr ∧ ∀ f, (∀ c, f c ∈ G.lieC) → Kr f = Kop f := by
  have hexp' := isWalkExpansion_tsum (K := realD K hG) (Φ := Φ) ((coef_summable (cf := fun _ => 1) (κp := 0) hsep hδ hK
    (fun ι y y' => norm_one_le_exp hδ (ω ι) y y') fun ι _ => hadm.mono (Set.subset_univ _)).congr fun ι => one_smul ℂ _)
  refine ⟨_, hexp', fun f hf => (hexp' f).unique ?_⟩
  refine real_expansion (dataConj hG _) (dataConj hG _) Φ hΦ Kop hexp (fun g hg hg' => ?_) f hf
  have h3 : restrBonds R g ∈ realOn hG R := (mem_realOn hG).2 ⟨by
    funext c; rw [restr_apply, restr_apply]; split_ifs <;> rfl, fun c => by
    rw [restr_apply]
    split_ifs
    · exact GaugeGroup.mem_lie_iff.2 ⟨hg c, congrFun hg' c⟩
    · exact G.zero_mem_lie⟩
  have h4 := hreal _ h3
  rw [hres] at h4
  exact ⟨fun c => (GaugeGroup.mem_lie_iff.1 (h4 c)).1, funext fun c => (GaugeGroup.mem_lie_iff.1 (h4 c)).2⟩

end Restrict

/-! ### The families of a step -/

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n))

/-- The walks of the family of `Γ_S⁻¹`. -/
@[reducible] def ωI := stω₁ hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb

/-- The terms of the family of `Γ_S⁻¹`. -/
@[reducible] def KI₀ := stK₁ hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU Sb 0

/-- **The terms of the real version of the family of `Γ_S⁻¹`.** -/
def KI := realD (A.KI₀ Sb) hG

variable {Sb}

theorem famI (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) : ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT))
    (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (2 * F.CinvU) 0 F.δI (A.ωI Sb) b (A.KI Sb) := by
  obtain ⟨b, hb⟩ := (A.fam Sb hSb).1.famK
  exact ⟨b, real_family hG (dataConj hG _) (dataConj hG _) (dataKind_isBlockNorm (N := N) (TT) A.hRM)
    dataKind_isSeminormKind (QGamXT_conj G) (hb 0 ⟨le_rfl, hγr⟩)⟩

/-- **The family of `Γ_S⁻¹` is an expansion of the inverse** of the restriction of `Γ_S` to the data on `S`, extended by zero. -/
theorem exists_inverse {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (hγr : 0 ≤ F.γr)
    (hSb : Sb ⊆ bStarO S n) :
    ∃ C : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat), IsWalkExpansion (A.KI Sb) Φ C ∧ ∀ μ, (∀ c, μ c ∈ G.lieC) →
      (∀ c, C μ c ∈ G.lieC) ∧ restrBonds (ulpS S mw hmw hC Sb) (C μ) = C μ ∧
        GB hG ΩD Φ σ Sb (C μ) = restrBonds (ulpS S mw hmw hC Sb) μ ∧ C (GB hG ΩD Φ σ Sb μ) = restrBonds (ulpS S mw hmw hC Sb) μ ∧
        (μ ∈ realOn hG (ulpS S mw hmw hC Sb) → C μ ∈ realOn hG (ulpS S mw hmw hC Sb)) := by
  obtain ⟨hP, hR'⟩ := A.fam Sb hSb
  obtain ⟨Inv, hI0, hI1, hexp⟩ := hP.expK 0 ⟨le_rfl, hγr⟩ Φ h.good σ h.st
  obtain ⟨Sq, -, -, q3⟩ := hR'.expT Φ h.good σ h.st h.real h.symm h.pos
  set R := ulpS S mw hmw hC Sb with hRd
  have e : ∀ g : LBond (TT) → Mat, restrS S n Sb g = restrBonds R g := fun g => by
    funext c
    refine (@WalkFamilies.restrS_apply N S n Sb g c).trans (Eq.trans ?_ (restr_apply R g c).symm)
    exact if_congr Iff.rfl rfl rfl
  have hrr := fun g : LBond (TT) → Mat => restr_twice R g
  have hI2 : ∀ g, Inv g = restrBonds R (Inv (restrBonds R g)) := fun g => by
    have h1 := congrArg (fun L : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) => L g) hI0
    refine h1.trans ((e _).trans ?_)
    exact congrArg (fun x => restrBonds R (Inv x)) (e g)
  have hI3 : ∀ g, Inv (restrBonds R g) = Inv g := fun g => by rw [hI2 (restrBonds R g), hrr, ← hI2]
  have hz : ∀ g : LBond (TT) → Mat, (((0 : ℝ) : ℂ) • restrS (N := N) S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb :
      (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) g = GB hG ΩD Φ σ Sb g := fun g => by
    have h1 : ∀ x y : LBond (oldSeq S n) → Mat, ((0 : ℝ) : ℂ) • x + y = y := fun x y => by
      rw [Complex.ofReal_zero, zero_smul, zero_add]
    exact h1 _ _
  have hI4 : ∀ μ : LBond (TT) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧ GB hG ΩD Φ σ Sb (Inv μ) = restrBonds R μ ∧
      Inv (GB hG ΩD Φ σ Sb μ) = restrBonds R μ := fun μ hμ => by
    obtain ⟨a1, a2, a3⟩ := hI1 μ hμ
    exact ⟨a1, (hz _).symm.trans (a2.trans (e μ)), (congrArg Inv (hz μ).symm).trans (a3.trans (e μ))⟩
  have hlie : ∀ {x : Mat}, x ∈ G.lie → x ∈ G.lieC := fun hx => G.lie_subset_lieC hx
  -- the inverse is real
  have hI5 : ∀ μ ∈ realOn hG R, Inv μ ∈ realOn hG R := fun μ hμ => by
    obtain ⟨b1, b2, b3, -, -⟩ := q3 μ hμ
    obtain ⟨c1, -, c3, -, -⟩ := q3 (Sq μ) b1
    have h1 : GB hG ΩD Φ σ Sb (Sq (Sq μ)) = μ := by
      refine (show GB hG ΩD Φ σ Sb (Sq (Sq μ)) = Sq (GB hG ΩD Φ σ Sb (Sq μ)) from c3.symm).trans (Eq.trans (congrArg Sq ?_) b2)
      exact b3.symm
    have h2 : Inv μ = Sq (Sq μ) := (congrArg Inv h1.symm).trans
      ((hI4 (Sq (Sq μ)) fun c => hlie (((mem_realOn hG).1 c1).2 c)).2.2.trans ((mem_realOn hG).1 c1).1)
    rw [h2]; exact c1
  obtain ⟨b, hb⟩ := A.famI hγr hSb
  obtain ⟨C, hC1, hC2⟩ := exists_real_expansion A.hsep F.δI_pos hb h.good.1 h.conj hexp (R := R) hI3
    fun μ hμ => ((mem_realOn hG).1 (hI5 μ hμ)).2
  refine ⟨C, hC1, fun μ hμ => ?_⟩
  obtain ⟨d1, d2, d3⟩ := hI4 μ hμ
  rw [hC2 μ hμ]
  refine ⟨d1, by rw [hI2 μ, hrr], d2, ?_, hI5 μ⟩
  exact (hC2 _ fun c => gammaS_mem_lieC hG S n ΩD Φ.U Φ.J σ Sb μ c).trans d3

/-- The family of `Γ_S` is an expansion of `Γ_S`. -/
theorem exists_gamma {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (hSb : Sb ⊆ bStarO S n) :
    ∃ Kr, IsWalkExpansion (A.KΓ Sb) Φ Kr ∧ ∀ f, (∀ c, f c ∈ G.lieC) → Kr f = GB hG ΩD Φ σ Sb f := by
  obtain ⟨hP, -⟩ := A.fam Sb hSb
  have hexp : IsWalkExpansion (A.KΓ₀ Sb) Φ (GB hG ΩD Φ σ Sb) := by
    have h1 := IsWalkExpansion.sum ((hP.expF Φ h.good).2 σ h.st) (hP.expD Φ h.good σ h.st)
    intro f
    convert h1 f using 1
    exact (add_sub_cancel (GammaS hG S n ΩD Φ.U 0 σ Sb f) (GammaS hG S n ΩD Φ.U Φ.J σ Sb f)).symm
  have hres := fun f => restr_of_exp (Sb := Sb) hexp (fun ι => by
    rcases ι with ι | ι
    · exact hP.restrF ι Φ
    · exact hP.restrD ι Φ) f
  obtain ⟨b, hb⟩ := A.famΓ hSb
  exact exists_real_expansion A.hsep F.δI_pos hb h.good.1 h.conj hexp (fun f => (hres f).1) h.real

/-! ### The family of the mean -/

variable (Sb)

/-- The walks of the family of the mean: the composed walks of the linked pairs. -/
@[reducible] def meanω := prodW (A.ωI Sb) (A.ωΓ (bStarO S n))

/-- **The terms `K_ι = 1_{in}C_{ι₁}1_{in}Γ_{ι₂}1_{out}`** of the mean, for the inner bonds `S` and the outer bonds `𝖻^*(𝒪) ∖ S`. -/
def meanK : ProdIdx (A.ωI Sb) (A.ωΓ (bStarO S n)) → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  prodK (fun ι Φ => (restrBonds (ulpS S mw hmw hC Sb)).comp ((A.KI Sb ι Φ).comp (restrBonds (ulpS S mw hmw hC Sb))))
    fun ι Φ => (A.KΓ (bStarO S n) ι Φ).comp (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)))

/-- The constant `C'_K` of the family. -/
def _root_.CoreLean.WalkFamilies.ActNums.meanC (F : ActNums) (T : SeqDom) (CD : ℝ) : ℝ :=
  T.toContSeq.c1 (1 / 4) F.δI * countN2 T.L F.RW * (2 * F.CinvU) * (F.CU + CD)

variable {Sb}

/-- **`lem:localised-mean`(i)**: the terms form a family with the constants `(C'_K, 0, ½δ_Γ)`. -/
theorem mean_family (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) :
    ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.meanC (TT) CD) 0
      (F.δI / 2) (A.meanω Sb) b (A.meanK Sb) := by
  obtain ⟨b₁, h1⟩ := A.famI hγr hSb
  obtain ⟨b₂, h2⟩ := A.famΓ (Sb := bStarO S n) subset_rfl
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  exact ⟨_, (prod_family A.hsep ((h1.restr_right (ulpS S mw hmw hC Sb)).restr_left (ulpS S mw hmw hC Sb))
    (h2.restr_right (ulpS S mw hmw hC (bStarO S n \ Sb))) hbn hbn F.δI_pos hr1 (by
      rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]; exact mul_nonneg F.δI_pos.le (Nat.cast_nonneg _))).recast
    (by unfold ActNums.meanC; rw [Int.natAbs_zero, pow_zero, mul_one]) (add_zero 0) (fun _ => rfl) fun _ _ => rfl⟩

variable (hG) in
/-- **The mean `a = C^{(n)}(Λ)ΓA^{out}`** of the data `f` on the outer bonds: it lives on the inner bonds `S`, and `Γ_Sa = 1_SΓ1_{out}f`. -/
structure IsInnerMean (Sb : Set (Bd S n)) (Φ : Quad (TT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (f a : LBond (TT) → Mat) : Prop where
  mem : ∀ c, a c ∈ G.lieC
  supp : restrBonds (ulpS S mw hmw hC Sb) a = a
  eq : GB hG ΩD Φ σ Sb a = restrBonds (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ (bStarO S n) (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) f))

variable {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

theorem restr_mem {R : Set (LBond (TT))} {f : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) (c) : restrBonds R f c ∈ G.lieC := by
  rw [restr_apply]; split_ifs
  exacts [hf c, G.lie_subset_lieC G.zero_mem_lie]

/-- **The mean exists**, and it has values in `𝔤` if the outer field and the quadratic form have. -/
theorem exists_isInnerMean (h : A.Bg Sb Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {f : LBond (TT) → Mat} :
    ∃ a, IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a := by
  obtain ⟨C, -, hC2⟩ := A.exists_inverse h hγr hSb
  obtain ⟨c1, c2, c3, -, -⟩ := hC2 _ (restr_mem (R := ulpS S mw hmw hC Sb)
    fun c => gammaS_mem_lieC hG S n ΩD Φ.U Φ.J σ (bStarO S n) (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) f) c)
  exact ⟨_, c1, c2, c3.trans (restr_twice _ _)⟩

/-- **The family is an expansion of the mean at the background** (`lem:localised-mean`(i)); in particular the mean is unique. -/
theorem IsInnerMean.hasSum (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) {f a : LBond (TT) → Mat}
    (hf : ∀ c, f c ∈ G.lieC) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) : HasSum (fun ι => A.meanK Sb ι Φ f) a := by
  obtain ⟨C, hC1, hC2⟩ := A.exists_inverse h hγr hSb
  obtain ⟨Kr, hK1, hK2⟩ := A.exists_gamma h' subset_rfl
  obtain ⟨b₁, h1⟩ := A.famI hγr hSb
  obtain ⟨b₂, h2⟩ := A.famΓ (Sb := bStarO S n) subset_rfl
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hexp := prod_expansion A.hsep ((h1.restr_right (ulpS S mw hmw hC Sb)).restr_left (ulpS S mw hmw hC Sb))
    (h2.restr_right (ulpS S mw hmw hC (bStarO S n \ Sb))) hbn hbn hbn F.δI_pos hr1 (by
      rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]; exact mul_nonneg F.δI_pos.le (Nat.cast_nonneg _)) Φ
    ((restrBonds (ulpS S mw hmw hC Sb)).comp (C.comp (restrBonds (ulpS S mw hmw hC Sb))))
    (Kr.comp (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)))) h.good.1
    (fun g => (restrBonds (ulpS S mw hmw hC Sb)).hasSum (hC1 (restrBonds (ulpS S mw hmw hC Sb) g)))
    (fun g => hK1 (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) g)) f
  have e : restrBonds (ulpS S mw hmw hC Sb) (C (restrBonds (ulpS S mw hmw hC Sb)
      (Kr (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)) f)))) = a := by
    rw [hK2 _ (restr_mem hf), ← ha.eq, (hC2 a ha.mem).2.2.2.1, ha.supp, ha.supp]
  rw [← e]
  exact hexp

/-! ### The localised mean -/

variable (Sb)

/-- **The localised mean `ã(b)`**: the sum over the walks of `I_r` at the first end of `b`. -/
def localMean (r : ℝ) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) (c : LBond (TT)) : Mat :=
  nearSum r (A.meanω Sb) (A.meanK Sb) (cm c) Φ f c

variable {Sb}

/-- **`lem:localised-mean`(ii)**: `‖a(b) - ã(b)‖ ≤ C_K e^{-δ_Γr/4} sup‖A^{out}‖` at the background, with
`C_K = N_𝒟C'_Kc₁(½, ½δ_Γ)e^{δ_ΓD_c/2}`. -/
theorem IsInnerMean.norm_sub_localMean_le (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) {f a : LBond (TT) → Mat}
    (hf : ∀ c, f c ∈ G.lieC) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) (r : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ c, ‖f c‖ ≤ t) (c : LBond (TT)) :
    ‖a c - A.localMean Sb r Φ f c‖ ≤ countND F.RW * F.meanC (TT) CD * (TT).toContSeq.c1 (1 / 2) (F.δI / 2) *
      Real.exp (-(F.δI / 2 / 2 * (r - 2 * diamC (TT) F.RW))) * t := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb hr1
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := TT)
  obtain ⟨h1, h2⟩ := hb.tail_le hbn hbn hsn hsn A.hsep (by linarith only [F.δI_pos]) A.r1' h.good.1 r f ht0
    fun y => dataKind_blk_le (TT) Φ.U f y (fun c' _ => ht c') ht0
  rw [data_value_eq A.hRM hb h.good.1 (ha.hasSum A h h' hγr hSb hr1 hf) r h1 c]
  show ‖nearSum r (A.meanω Sb) (A.meanK Sb) (cm c) Φ f c + _ - nearSum r (A.meanω Sb) (A.meanK Sb) (cm c) Φ f c‖ ≤ _
  rw [add_sub_cancel_left]
  exact (le_dataKind_blk (TT) Φ.U _ rfl).trans (h2 (layerInitialCenter c))

/-- **`lem:localised-mean`(iii), the locality**: `ã(b)` depends on the pair and on the outer field on the part of `X_r(b)` in the zone of the walks only. -/
theorem localMean_congr (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) {r : ℝ} {c : LBond (TT)} {Φ Φ' : Quad (TT) N}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ)
    (hE : Φ.EqOn Φ' (nearSet r F.RW (cm c) ∩ walkZone A.hD F.RW)) {f f' : LBond (TT) → Mat}
    (hf : ∀ c', cm c' ∈ nearSet r F.RW (cm c) ∩ walkZone A.hD F.RW → f c' = f' c') :
    A.localMean Sb r Φ f c = A.localMean Sb r Φ' f' c := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb hr1
  refine congrFun (nearSum_congr hb A.hsep hΦ hE fun X hX => funext fun c' => ?_) c
  show (if cm c' ∈ X then f c' else 0) = if cm c' ∈ X then f' c' else 0
  split_ifs with h
  · exact hf c' (hX h)
  · rfl

/-- **`lem:localised-mean`(iii), the covariance** under the complex gauge transformations which map an admissible pair to an admissible one. -/
theorem localMean_gauge (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) {r : ℝ} {c : LBond (TT)} {Φ : Quad (TT) N}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ)
    (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) (Φ.gauge u))
    (f : LBond (TT) → Mat) :
    A.localMean Sb r (Φ.gauge u) (fun c' => Ad (u (cm c')) (f c')) c = Ad (u (cm c)) (A.localMean Sb r Φ f c) := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb hr1
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := TT)
  exact congrFun (nearSum_gauge hb hbn hbn hsn hsn A.hsep (by linarith only [F.δI_pos]) hΦ u hu hΦu f) c

/-- **`lem:localised-mean`(iii), the holomorphy** in the entries of the pair. -/
theorem localMean_analyticAt (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) {r : ℝ} {c : LBond (TT)}
    (U : Config N (SequenceAverages.N0 (TT))) (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) (f : LBond (TT) → Mat) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) (hv : ∀ w, LieCQuad G (v + φ w))
    (hadm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) (Quad.move U v)) :
    AnalyticAt ℂ (fun w => A.localMean Sb r (Quad.move U (v + φ w)) f c) 0 := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb hr1
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := TT)
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (TT) => Matrix (Fin N) (Fin N) ℂ) c).analyticAt _).comp
    (nearSum_analyticAt hb hbn hbn hsn hsn A.hsep (by linarith only [F.δI_pos]) A.loc U v f φ hv hadm)

theorem restr_herm {R : Set (LBond (TT))} {f : LBond (TT) → Mat} (hf : ∀ c, (f c)ᴴ = f c) (c) : (restrBonds R f c)ᴴ = restrBonds R f c := by
  rw [restr_apply]; split_ifs
  exacts [hf c, Matrix.conjTranspose_zero]

/-- The terms of the mean have values in `𝔤^c`. -/
theorem meanK_mem (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (ι) {f : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) (c) :
    A.meanK Sb ι Φ f c ∈ G.lieC :=
  restr_mem (realD_lie _ hG ((A.fam Sb hSb).1.lieK 0 ⟨le_rfl, hγr⟩) _ _ _ (restr_mem (A.lieΓ subset_rfl _ _ _ (restr_mem hf)))) c

/-- The terms of the mean are Hermitean at a real pair and a Hermitean field. -/
theorem meanK_herm (hΦ : Φ.conj = Φ) (ι) {f : LBond (TT) → Mat} (hf : ∀ c, (f c)ᴴ = f c) (c) :
    (A.meanK Sb ι Φ f c)ᴴ = A.meanK Sb ι Φ f c :=
  restr_herm (realD_herm _ hG _ hΦ (restr_herm (realD_herm _ hG _ hΦ (restr_herm hf)))) c

/-- The localised mean is the sum of the values of its terms. -/
theorem localMean_hasSum (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) {r : ℝ} {c : LBond (TT)}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ) (f : LBond (TT) → Mat) :
    HasSum (fun ι : NearIdx r (A.meanω Sb) (cm c) => A.meanK Sb ι.1 Φ f c) (A.localMean Sb r Φ f c) := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb hr1
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := TT)
  exact Pi.hasSum.1 (nearSum_summable hb hbn hbn hsn hsn A.hsep (by linarith only [F.δI_pos]) hΦ f).hasSum c

/-- **`lem:localised-mean`(iii)**: `ã(b)` has its values in `𝔤^c`, and in `𝔤` at a real pair and an outer field with values in `𝔤`. -/
theorem localMean_mem (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) {r : ℝ} {c : LBond (TT)}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ) {f : LBond (TT) → Mat} :
    ((∀ c, f c ∈ G.lieC) → A.localMean Sb r Φ f c ∈ G.lieC) ∧
      (Φ.conj = Φ → (∀ c, f c ∈ G.lie) → A.localMean Sb r Φ f c ∈ G.lie) := by
  have hs := A.localMean_hasSum hγr hSb hr1 hΦ f
  have h1 : (∀ c, f c ∈ G.lieC) → A.localMean Sb r Φ f c ∈ G.lieC := fun hf =>
    (GaugeGroup.mem_lieCSubmodule hG).1 ((Submodule.isClosed_of_finiteDimensional (G.lieCSubmodule hG)).mem_of_tendsto hs
      (Filter.Eventually.of_forall fun T => (G.lieCSubmodule hG).sum_mem fun ι _ =>
        (GaugeGroup.mem_lieCSubmodule hG).2 (A.meanK_mem hγr hSb ι.1 hf c)))
  refine ⟨h1, fun hc hf => GaugeGroup.mem_lie_iff.2 ⟨h1 fun c => G.lie_subset_lieC (hf c), ?_⟩⟩
  exact (hs.matrix_conjTranspose.congr_fun fun ι =>
    (A.meanK_herm hc ι.1 (fun c' => (GaugeGroup.mem_lie_iff.1 (hf c')).2) c).symm).unique hs

end ActStep

/-- **`lem:localised-mean`(iv)** (`eq:localised-mean-split`) for a symmetric form `⟨·, Γ·⟩` and `a = ã + e`. -/
theorem localised_mean_split {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hT : ∀ x y, T x y = T y x)
    (A at' e : V) : T (A + (at' + e)) (A + (at' + e)) = T (A + at') (A + at') + 2 * T A e + 2 * T at' e + T e e := by
  simp only [map_add, LinearMap.add_apply, hT e A, hT e at']
  ring

end WalkFamilies
end CoreLean

end
