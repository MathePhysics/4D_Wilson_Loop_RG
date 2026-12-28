module

public import CoreLean.WalkIsWideStep
public import CoreLean.BGA5
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.StepActGeom
public import CoreLean.StepUnitReal
public import CoreLean.StepUnitRoot
public import CoreLean.NearGraph
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The operators with parameters of the activities at a step (`def:fluctuation-activities`(iii))

* `ActNums`: the numbers of `unit_step`; `ActStep`: a step with its walk sequence, on which the families of the unit
  lattice exist for every set `S ⊂ 𝖻^*(𝒪)` of bonds;
* `ActStep.KΓ`, `ActStep.KT`: the real versions of the families of `Γ_S` (the union of the families of
  `lem:unit-form-walks`(i) and `lem:unit-second-entry`(ii)) and of `Γ_S^{-1/2}` (`lem:square-root-walks`);
* `ActStep.cf`: the parameter `s_ω` of a walk, the product of `s(Δ)` over the cubes `Δ` of `π_{n+1}` outside `Z'_0` which
  meet `X⁺(ω)`; `cf_le`, `cf_adm`: its bound and the domain on which the quadruple is read;
* `ActStep.opΓ`, `ActStep.opT`: the operators `Γ(s)`, `T(s)`;
* `ActStep.far_left`, `ActStep.far_near`: the distances of the walks which meet a cube outside `Z'_0` (step A). -/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The numbers of the families of the unit lattice** (`unit_step`). -/
structure ActNums where
  RW : ℕ
  RX : ℕ
  m' : ℕ
  e : ℕ
  hRW : 2 ≤ RW
  hRXW : RX ≤ RW
  hme : m' + 1 ≤ e
  β : ℝ
  ccube : ℝ
  cE : ℝ
  cGam : ℝ
  cGam' : ℝ
  cGam'U : ℝ
  aw : ℝ
  γr : ℝ
  γbF : ℝ
  γbU : ℝ
  CU : ℝ
  δU : ℝ
  δI : ℝ
  CinvU : ℝ
  CT : ℝ
  /-- the constant `C_log` of `lem:logarithm-walks` -/
  CL : ℝ
  γf : ℝ
  /-- the constant `4c₁` of the sums over the bonds of a layer at the rates of the families -/
  cS : ℝ
  CU_nonneg : 0 ≤ CU
  δI_pos : 0 < δI
  δI_le : δI ≤ δU / 2
  CT_nonneg : 0 ≤ CT
  CL_nonneg : 0 ≤ CL
  γf_pos : 0 < γf
  cS_nonneg : 0 ≤ cS

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- The local domains `𝔔_{ΓX}` of a step. -/
abbrev ActNums.dom (F : ActNums) (G : GaugeGroup N) (γ : ℝ) {T : SeqDom} (n : ℕ) {hM : 12 ≤ T.L ^ T.mM}
    {hR : 12 * T.L ≤ T.R} : DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGamXT (hM := hM) (hR := hR) (N := N) G F.ccube F.cE F.RX F.cGam F.RW n F.cGam' γ F.β

/-- **A step with the walk families of its unit lattice** (see the module documentation); `γ` is the coupling of the
local domains and `C_D` the constant of the family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`. -/
structure ActStep {G : GaugeGroup N} (hG : G.LieInput) (rM : ℝ) (F : ActNums) {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k)
    {mw : ℕ} (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (ΩD : Set (Tor (ellT S.L S.mT))) [Fact (S.IsWide ΩD)] (γ CD : ℝ) : Prop where
  hM : 12 ≤ (TT).L ^ (TT).mM
  hR : 12 * (TT).L ≤ (TT).R
  heM : F.e + 1 ≤ (TT).mM
  hD : GridDirichlet (TT) hM hR ΩD
  hsep : 27 * ((20 + 2 * F.RW) * (TT).L) ≤ (TT).R
  loc : IsLocalDomains G (F.dom G γ (T := TT) n (hM := hM) (hR := hR))
  CD_nonneg : 0 ≤ CD
  CD_le : CD ≤ 1
  fam : ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
    UnitPieces hG hD F.hme heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF
        F.γbU F.CU F.δU CD F.δI F.CinvU F.γf Sb ∧
      UnitRoot hG hD F.hme heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF F.γbU
        F.δI F.CT F.CL Sb
  h28 : 28 ≤ S.L
  size : (20 + 2 * F.RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM
  r1 : ((TT).toContSeq).r1 (1 / 2) (F.δI / 8 / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)
  r1' : ((TT).toContSeq).r1 (1 / 2) (F.δI / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)
  c1 : 4 * ((TT).toContSeq).c1 (1 / 2) (F.δI / 8 / 2) ≤ F.cS
  c1' : 4 * ((TT).toContSeq).c1 (1 / 2) (F.δI / 2) ≤ F.cS

/-! ### The grid `π_{n+1}` as cells of the walk sequence -/

lemma gctr_injective (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) : Function.Injective (gctr S j) := by
  have key : ∀ (p : ℝ) (_ : gridSide S (S.L ^ S.mM) j * (scaleCells S j : ℝ) = p) (C C' : (scaleGrid S j).Idx),
      (fun ν => ((gridSide S (S.L ^ S.mM) j * ((C ν).val : ℝ) : ℝ) : AddCircle p)) =
        (fun ν => ((gridSide S (S.L ^ S.mM) j * ((C' ν).val : ℝ) : ℝ) : AddCircle p)) → C = C' := by
    rintro p rfl C C' h
    exact DomainGrid.centre_injective (gridSide_pos S S.mM j) h
  exact fun C C' h => key _ (scale_period S hj) C C' h

/-- The parameters of the cubes of `π_j` as a function on the centres of the cubes. -/
def sTor (S : SeqDom) (j : ℕ) (s : (scaleGrid S j).Idx → ℂ) : Tor (ellT S.L S.mT) → ℂ :=
  fun c => if h : ∃ C, gctr S j C = c then s h.choose else 0

lemma sTor_gctr (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (s : (scaleGrid S j).Idx → ℂ) (C : (scaleGrid S j).Idx) :
    sTor S j s (gctr S j C) = s C := by
  have h : ∃ C', gctr S j C' = gctr S j C := ⟨C, rfl⟩
  rw [sTor, dite_eq_left h, gctr_injective S hj h.choose_spec]

lemma piSide_step (S : SeqDom) (n : ℕ) : gridSide S (S.L ^ (S.mM + 1)) n = gridSide S (S.L ^ S.mM) (n + 1) := by
  unfold gridSide sp
  push_cast
  rw [pow_succ, pow_succ]; ring

/-- The cubes of `σ₀` are the cubes of `π_{n+1}` whose indices are not in `Z'_0`. -/
lemma exists_of_paramCubes (S : SeqDom) {n : ℕ} (hj : n + 1 ≤ S.k) (Z' : Finset (scaleGrid S (n + 1)).Idx)
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ paramCubes (S := S) (S.mM + 1) n (gset S (n + 1) Z')) :
    ∃ C, C ∉ Z' ∧ gctr S (n + 1) C = c := by
  obtain ⟨hcL, hcY⟩ := hc
  have e : piSide (S := S) (S.mM + 1) n = gridSide S (S.L ^ S.mM) (n + 1) := piSide_step S n
  rw [e] at hcL hcY
  obtain ⟨C, rfl⟩ := exists_gctr S hj hcL
  exact ⟨C, fun hC => hcY (Set.subset_biUnion_of_mem (u := fun C => cell (gridSide S (S.L ^ S.mM) (n + 1))
    (gctr S (n + 1) C)) hC), rfl⟩

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))

/-! ### The real versions of the families -/

/-- The index set of a family. -/
def IdxOf {α : Type*} {β : Type*} (_ : α → β) : Type _ := α

/-- The walks of the family of `Γ_S`. -/
abbrev ωΓ₀ := Sum.elim (stωF A.hD F.RW F.RX F.hRW F.hRXW)
  (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).ω

/-- The terms of the family of `Γ_S`. -/
abbrev KΓ₀ := Sum.elim (stKF hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbF Sb)
  (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).K

/-- The walks of the family of `Γ_S^{-1/2}`. -/
abbrev ωT₀ := stωT hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb

/-- The terms of the family of `Γ_S^{-1/2}`. -/
abbrev KT₀ := stKT hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU F.γr Sb

/-- The index set of the family of `Γ_S`. -/
def IΓ := IdxOf (A.ωΓ₀ Sb)

/-- The index set of the family of `Γ_S^{-1/2}`. -/
def IT := IdxOf (A.ωT₀ Sb)

/-- The walks of the family of `Γ_S`. -/
def ωΓ : A.IΓ Sb → RWalk A.hD F.RW := A.ωΓ₀ Sb

/-- **The terms of the real version of the family of `Γ_S`.** -/
def KΓ : A.IΓ Sb → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) := realD (A.KΓ₀ Sb) hG

/-- The walks of the family of `Γ_S^{-1/2}`. -/
def ωT : A.IT Sb → RWalk A.hD F.RW := A.ωT₀ Sb

/-- **The terms of the real version of the family of `Γ_S^{-1/2}`.** -/
def KT : A.IT Sb → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) := realD (A.KT₀ Sb) hG

variable {Sb}

include A in
lemma hRM : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM := by
  have h1 := A.hsep
  have h2 : 1 ≤ (TT).L ^ (TT).mM := Nat.one_le_pow _ _ (TT).Lpos
  calc (TT).L ≤ 27 * ((20 + 2 * F.RW) * (TT).L) := by
        rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ (TT).R := h1
    _ ≤ (TT).R * (TT).L ^ (TT).mM := Nat.le_mul_of_pos_right _ h2

theorem famΓ₀ (hSb : Sb ⊆ bStarO S n) : ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT))
    (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.CU + CD) 0 F.δI (A.ωΓ₀ Sb) b (A.KΓ₀ Sb) := by
  obtain ⟨b, hb⟩ := (A.fam Sb hSb).1.famF
  obtain ⟨b', hb'⟩ := (A.fam Sb hSb).1.famD
  have h : F.δI ≤ F.δU := by linarith only [F.δI_le, F.δI_pos]
  exact ⟨_, (hb.mono_rate (dataKind_isBlockNorm (N := N) (TT) A.hRM).nonneg h).sumElim hb'⟩

/-- **The real version of the family of `Γ_S`** is a family with the constants `(C_U + C_D, 0, δ_I)`. -/
theorem famΓ (hSb : Sb ⊆ bStarO S n) : ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT))
    (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.CU + CD) 0 F.δI (A.ωΓ Sb) b (A.KΓ Sb) := by
  obtain ⟨b, hb⟩ := A.famΓ₀ hSb
  exact ⟨b, real_family hG (dataConj hG _) (dataConj hG _) (dataKind_isBlockNorm (N := N) (TT) A.hRM)
    dataKind_isSeminormKind (QGamXT_conj G) hb⟩

/-- **The real version of the family of `Γ_S^{-1/2}`** is a family with the constants `(C_{1/2}, 0, δ_I/8)`. -/
theorem famT (hSb : Sb ⊆ bStarO S n) : ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT))
    (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) F.CT 0 (F.δI / 8) (A.ωT Sb) b (A.KT Sb) := by
  obtain ⟨b, hb⟩ := (A.fam Sb hSb).2.famT
  exact ⟨b, real_family hG (dataConj hG _) (dataConj hG _) (dataKind_isBlockNorm (N := N) (TT) A.hRM)
    dataKind_isSeminormKind (QGamXT_conj G) hb⟩

theorem lieΓ₀ (hSb : Sb ⊆ bStarO S n) (ι) (Φ : Quad (TT) N) : PresLie G (A.KΓ₀ Sb ι Φ) := by
  rcases ι with ι | ι
  · exact (A.fam Sb hSb).1.lieF ι Φ
  · exact (A.fam Sb hSb).1.lieD ι Φ

theorem lieΓ (hSb : Sb ⊆ bStarO S n) (ι) (Φ : Quad (TT) N) : PresLie G (A.KΓ Sb ι Φ) :=
  realD_lie _ hG (A.lieΓ₀ hSb) ι Φ

theorem lieT (hSb : Sb ⊆ bStarO S n) (ι) (Φ : Quad (TT) N) : PresLie G (A.KT Sb ι Φ) :=
  realD_lie _ hG (A.fam Sb hSb).2.lieT ι Φ

/-! ### The parameters -/

lemma hmn (_ : ActStep hG rM F hj hmw hC ΩD γ CD) : S.mM + 1 + n ≤ (TT).mT + (TT).k := by
  have h1 := S.mM_le
  show S.mM + 1 + n ≤ S.mT + S.k
  omega

/-- **The parameter `s_ω`** of a walk for the centre `Z'_0`: the product of `s(Δ)` over the cubes `Δ` of `π_{n+1}` outside
`Z'_0` which meet `X⁺(ω)`. -/
def cf (Z : Finset (scaleGrid S n).Idx) (s : (scaleGrid S (n + 1)).Idx → ℂ) (ω : RWalk A.hD F.RW) : ℂ :=
  cellParam (cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z))) (sTor S (n + 1) s) ω

/-- **`|s_ω| ≤ e^{16κ}e^{δd_ω/2}`** for `|s| ≤ e^κ`, `2^{14}κ ≤ δM`. -/
theorem cf_le (Z : Finset (scaleGrid S n).Idx) {s : (scaleGrid S (n + 1)).Idx → ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ S.mM) (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ)
    (ω : RWalk A.hD F.RW) (y y' : Site (SequenceAverages.N0 (TT))) :
    ‖A.cf Z s ω‖ ≤ Real.exp (16 * κ) * Real.exp (δ / 2 * ω.dist y y') := by
  have hL : 1 ≤ S.L := S.Lpos
  refine paramP_walks (S := TT) A.hD (m := S.mM + 1) (n := n) (show 4 < S.L by have := A.h28; omega) ?_
    (show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅ by simp) A.hmn (gset S (n + 1) (coarseSet S hj Z))
    (sTor S (n + 1) s) hκ hδ ?_ (fun c hc => ?_) ω y y'
  · exact A.size.trans (Nat.pow_le_pow_right hL (Nat.le_succ _))
  · refine hδM.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    exact pow_le_pow_right₀ (by exact_mod_cast hL) (Nat.le_succ _)
  · obtain ⟨C, hCZ, rfl⟩ := exists_of_paramCubes S hj _ hc
    rw [sTor_gctr S hj]
    exact hs C hCZ

/-- The set `Z^-` of a union `Z` of cubes of `π_{n+1}`: the sites of `Z` whose distance from the complement of `Z` in the
torus is at least `a₀`. -/
def Zm (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (W : Finset (scaleGrid S (n + 1)).Idx) :
    Set (Site (SequenceAverages.N0 (TT))) :=
  {x | (TT).ef x ∈ gset S (n + 1) W ∧ ∀ y : Tor (ellT (TT).L (TT).mT), y ∉ gset S (n + 1) W →
    SequenceAverages.a0 (TT) ≤ dist ((TT).ef x) y}

/-- **The sets `X⁺(ω)` of the terms with `s_ω ≠ 0` lie in `Z`** if `s` vanishes at the cubes outside `Z ⊃ Z'_0`. -/
theorem cf_Xplus (Z : Finset (scaleGrid S n).Idx) {s : (scaleGrid S (n + 1)).Idx → ℂ}
    {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W) (hs : ∀ C, C ∉ W → s C = 0)
    (ω : RWalk A.hD F.RW) (hω : A.cf Z s ω ≠ 0) : Xplus (S := TT) n ω ⊆ gset S (n + 1) W := by
  have hpos : 0 < piSide (S := TT) (S.mM + 1) n := by
    show 0 < gridSide S (S.L ^ (S.mM + 1)) n
    rw [piSide_step]; exact gridSide_pos S S.mM (n + 1)
  refine (Xplus_sub_YSigma (S := TT) A.hmn (Yc := gset S (n + 1) (coarseSet S hj Z))
    (σ := W.image (gctr S (n + 1))) hpos ω fun c hc => ?_).trans ?_
  · obtain ⟨C, -, rfl⟩ := exists_of_paramCubes S hj _ (mem_cellsP.1 hc).1
    have h := cellParam_ne_zero hω hc
    rw [sTor_gctr S hj] at h
    exact Finset.mem_image_of_mem _ (by by_contra hCW; exact h (hs C hCW))
  · refine Set.union_subset (Set.biUnion_subset_biUnion_left hW) (Set.iUnion₂_subset fun c hc => ?_)
    obtain ⟨C, hCW, rfl⟩ := Finset.mem_image.1 hc
    show cell (gridSide S (S.L ^ (S.mM + 1)) n) (gctr S (n + 1) C) ⊆ _
    rw [piSide_step]
    exact Set.subset_biUnion_of_mem (u := fun C => cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C)) hCW

/-- **The terms with `s_ω ≠ 0` are read on `Z^-`** if `s` vanishes at the cubes outside `Z ⊃ Z'_0`. -/
theorem cf_sub (Z : Finset (scaleGrid S n).Idx) {s : (scaleGrid S (n + 1)).Idx → ℂ}
    {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W) (hs : ∀ C, C ∉ W → s C = 0)
    (ω : RWalk A.hD F.RW) (hω : A.cf Z s ω ≠ 0) : ω.X ⊆ A.Zm W := by
  have hX := A.cf_Xplus Z hW hs ω hω
  -- a point of the torus within `a₀` of `X(ω)` is within `a_n ≥ a₀` of it, hence in `X⁺(ω)`
  refine fun x hx => ⟨hX (X_sub_Xplus (S := TT) n ω hx), fun y hy => ?_⟩
  refine Classical.byContradiction fun hlt => hy (hX ?_)
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
  refine Set.mem_iUnion₂.2 ⟨c, hc, Metric.mem_closedBall.2 ?_⟩
  have h1 : dist ((TT).ef x) (cubeC (S := TT) A.hM A.hR (q := c.1)) ≤ (((c.2 + 9 : ℕ) : ℝ) + 1) * sM (TT) c.1.1 := hxc
  have h2 := a0_le_sp (S := TT) n
  have h3 := dist_triangle y ((TT).ef x) (cubeC (S := TT) A.hM A.hR (q := c.1))
  have h4 := dist_comm y ((TT).ef x)
  push_cast at h1
  have h5 : dist ((TT).ef x) y < SequenceAverages.a0 (TT) := not_le.1 hlt
  linarith only [h1, h2, h3, h4, h5]

/-- **`Γ(s)`**, the operator with parameters of the real version of the family of `Γ_S`. -/
def opΓ (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  ∑' ι, A.cf Z s (A.ωΓ Sb ι) • A.KΓ Sb ι Φ

/-- **`T(s)`**, the operator with parameters of the real version of the family of `Γ_S^{-1/2}`. -/
def opT (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx)
    (s : (scaleGrid S (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  ∑' ι, A.cf Z s (A.ωT Sb ι) • A.KT Sb ι Φ

/-! ### The distances (step A) -/

/-- **A walk which meets a cube outside `Z'_0`** has a cube all of whose points are at a weighted distance `≥ ½M` from
`Z_0`. -/
theorem far_cube (Z : Finset (scaleGrid S n).Idx) (ω : RWalk A.hD F.RW)
    (hne : (cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω).Nonempty) :
    ∃ cb ∈ ω.cubes, ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ gset S n Z → ∀ z ∈ enl cb.1 (cb.2 + 9),
      1 / 2 * (S.L : ℝ) ^ S.mM ≤ (TT).dF x z := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨hcP, y, hy, hyc⟩ := mem_cellsP.1 hc
  obtain ⟨cb, hcb, hycb⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨C, hCZ, rfl⟩ := exists_of_paramCubes S hj _ hcP
  refine ⟨cb, hcb, fun x hx z hz => ?_⟩
  have hM12 : 12 ≤ S.L ^ S.mM := A.hM.trans (Nat.pow_le_pow_right S.Lpos hmw)
  refine walk_far S hj hmw hC A.hD (RW := F.RW) A.h28 A.size hM12 (ω.mem cb hcb).1 (ω.mem cb hcb).2 hycb hCZ ?_ hx hz
  rw [← piSide_step]
  exact hyc

/-- The walks with a parameter have a length of at least `½M` from every point of `Z_0`. -/
theorem far_left (Z : Finset (scaleGrid S n).Idx) (ω : RWalk A.hD F.RW)
    (hne : (cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω).Nonempty)
    {x : Site (SequenceAverages.N0 (TT))} (hx : (TT).ef x ∈ gset S n Z) (y : Site (SequenceAverages.N0 (TT))) :
    1 / 2 * (S.L : ℝ) ^ S.mM ≤ ω.dist x y := by
  obtain ⟨cb, hcb, h⟩ := A.far_cube Z ω hne
  have h1 := dist_ge_of_cube ω hcb x y (A := 1 / 2 * (S.L : ℝ) ^ S.mM) (B := 0)
    fun z hz => ⟨h x hx z hz, (TT).dF_nonneg _ _⟩
  rwa [add_zero] at h1

/-- The walks with a parameter have a length of at least `¼M` from every point near `Z_0`. -/
theorem far_near (Z : Finset (scaleGrid S n).Idx) (ω : RWalk A.hD F.RW)
    (hne : (cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω).Nonempty)
    {x : Site (SequenceAverages.N0 (TT))} (hx : (TT).ef x ∈ gset S n Z) (x' y : Site (SequenceAverages.N0 (TT)))
    (hxx' : (TT).dF x x' ≤ 1 / 4 * (S.L : ℝ) ^ S.mM) : 1 / 4 * (S.L : ℝ) ^ S.mM ≤ ω.dist x' y := by
  obtain ⟨cb, hcb, h⟩ := A.far_cube Z ω hne
  have h1 := dist_ge_of_cube ω hcb x' y (A := 1 / 4 * (S.L : ℝ) ^ S.mM) (B := 0) fun z hz => ⟨?_, (TT).dF_nonneg _ _⟩
  · rwa [add_zero] at h1
  · have h2 := h x hx z hz
    have h3 := (TT).dF_triangle x x' z
    linarith only [h2, h3, hxx']

end ActStep

end WalkFamilies
end CoreLean

end
