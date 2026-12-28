module

public import CoreLean.StepActPairForm
public import CoreLean.WilsonLoop.Core.InnerBackground
public import CoreLean.WilsonLoop.Core.StepGaussian

@[expose] public section

/-!
# The form of a step in the coordinates of the walk setting

The form `Γ = C^*Δ^{(n)}C` of a step (Core, `eq:step-gaussian`) is given in two ways: as a quadratic form on the functions on a set `T` of bonds of
the unit lattice (`unitRealForm`), and as the operator `Γ_S` on the data on the layers (`GammaS`), for which the inner integral is computed
(`ActStep.inner_background`). This file carries the form, the mean of the inner field, and the Lebesgue integral from the first to the second.

* `bondsOf`: the bonds of the lattice of the scale `n` which correspond to `T`; `ActStep.dataOf`: a function on `T` as data; `ActStep.exists_dataOf`: every
  real function on the bonds of the set is such data.
* `IsFormLink`: the two forms agree, and so do the two maps `C`.
* `ActStep.associated_unitRealForm`: the polar form is `⟨B, Γ_S B'⟩`; `ActStep.isInnerMean_dataOf`: the mean of `lem:gaussian-splitting` is the mean of
  `lem:localised-mean`; `ActStep.integral_dataOf`: the Lebesgue integral.
-/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup ComplexGauss
open CoreLean.WilsonLoop (StepForms unitRealForm unitInnerMean lieForm extendFluct piOrthonormalCoords)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)

/-- **The bonds of the lattice of the scale `n` which correspond to a set `T`** of bonds of the unit lattice. -/
def bondsOf (T : Finset (Fin 4 × Site (L * m))) : Set (Bd S n) := {b | (b.1, b.2.cast e) ∈ T}

variable (hG) in
/-- **The two forms of the unit lattice agree** at the pair `(U, J)` and the setting `σ`, on the forms on the bonds of the layers, and the two
projections `C` agree on the functions on `𝖻^*(𝒪)`. -/
structure IsFormLink (ΩD : Set (Tor (ellT S.L S.mT))) (d : StepForms hG (L * m)) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) : Prop where
  form : ∀ X X' : Form1 N (nn (hS S) S.mT S.k n), (∀ b ∉ bO S n, X b.1 b.2 = 0) → (∀ b ∉ bO S n, X' b.1 b.2 = 0) →
    d.form (Form1.cast e X) (Form1.cast e X') =
      (2 : ℂ)⁻¹ * (unitBil hG S n ΩD U J σ X X' + unitBil hG S n ΩD U J σ X' X)
  proj : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ b ∉ bStarO S n, X b.1 b.2 = 0) → d.proj (Form1.cast e X) = Form1.cast e (σ.Cmap X)
  cmap : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ b ∉ bStarO S n, X b.1 b.2 = 0) → ∀ b ∉ bO S n, σ.Cmap X b.1 b.2 = 0

namespace ActStep

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T T' : Finset (Fin 4 × Site (L * m))}

/-- The form of a function on `T`, on the lattice of the scale `n`. -/
def formOf (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) : Fd N S n := Form1.cast e.symm (lieForm hG T B)

/-- **A function on `T` as data.** -/
def dataOf (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) : LBond (TT) → Mat := A.lif (formOf e T B)

omit [NeZero N] in
theorem formOf_apply (B : T → LieSpace hG) (b : Bd S n) : formOf (S := S) e T B b.1 b.2 = lieForm hG T B b.1 (b.2.cast e) := by
  have h := Form1.cast_apply_cast e (Form1.cast e.symm (lieForm hG T B)) b.1 b.2
  rw [Form1.cast_cast] at h
  exact h.symm

omit [NeZero N] in
theorem formOf_of_mem (B : T → LieSpace hG) {b : Bd S n} (hb : b ∈ bondsOf e T) : formOf (S := S) e T B b.1 b.2 = LieSpace.val (B ⟨_, hb⟩) := by
  rw [formOf_apply]; exact WilsonLoop.lieForm_apply_of_mem B hb

omit [NeZero N] in
theorem formOf_of_notMem (B : T → LieSpace hG) {b : Bd S n} (hb : b ∉ bondsOf e T) : formOf (S := S) e T B b.1 b.2 = 0 := by
  rw [formOf_apply]; exact WilsonLoop.lieForm_apply_of_notMem B hb

omit [NeZero N] in
theorem cast_formOf (B : T → LieSpace hG) : Form1.cast e (formOf (S := S) e T B) = lieForm hG T B := by
  unfold formOf; rw [Form1.cast_cast]; rfl

/-- The data is real, and it vanishes off the bonds of the set. -/
theorem dataOf_mem (B : T → LieSpace hG) : A.dataOf e T B ∈ realOn hG (ulpS S mw hmw hC (bondsOf e T)) := by
  have h : ∀ c : LBond (TT), (∃ b : Bd S n, key S n b = c.1) ∨ A.dataOf e T B c = 0 := fun c => by
    by_cases h : ∃ b : Bd S n, key S n b = c.1
    · exact Or.inl h
    · exact Or.inr (Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => h ⟨b, hb⟩)
  refine (mem_realOn hG).2 ⟨funext fun c => ?_, fun c => ?_⟩
  · rw [restr_apply]
    split_ifs with hc
    · rfl
    · rcases h c with ⟨b, hb⟩ | h0
      · exact ((A.lif_of_key _ hb).trans (formOf_of_notMem e B fun hb' => hc ⟨b, hb', hb⟩)).symm
      · exact h0.symm
  · rcases h c with ⟨b, hb⟩ | h0
    · rw [show A.dataOf e T B c = _ from A.lif_of_key _ hb, formOf_apply]
      exact WilsonLoop.lieForm_apply_mem B _ _
    · rw [h0]; exact G.zero_mem_lie

/-- **Every real function on the bonds of the set is the data of a function on `T`.** -/
theorem exists_dataOf (hSb : bondsOf (S := S) e T ⊆ bO S n) {μ : LBond (TT) → Mat} (hμ : μ ∈ realOn hG (ulpS S mw hmw hC (bondsOf e T))) :
    ∃ B : T → LieSpace hG, A.dataOf e T B = μ := by
  obtain ⟨h1, h2⟩ := (mem_realOn hG).1 hμ
  refine ⟨fun b => LieSpace.mk (∑ c : LBond (TT), if key S n (b.1.1, b.1.2.cast e.symm) = c.1 then μ c else 0)
    (hG.sum_mem _ fun c _ => by split_ifs; exacts [h2 c, G.zero_mem_lie]), funext fun c => ?_⟩
  by_cases hc : c ∈ ulpS S mw hmw hC (bondsOf e T)
  · obtain ⟨b, hb, hk⟩ := hc
    refine (A.lif_of_key _ hk).trans ((formOf_of_mem e _ hb).trans ?_)
    show (∑ c' : LBond (TT), if key S n (b.1, (b.2.cast e).cast e.symm) = c'.1 then μ c' else 0) = μ c
    rw [Site.cast_cast_symm]
    exact A.unl_of_key μ hk
  · refine (congrFun ((mem_realOn hG).1 (A.dataOf_mem e (T := T) _)).1 c).symm.trans (Eq.trans ?_ (congrFun h1 c))
    rw [restr_apply, restr_apply, ite_eq_right hc, ite_eq_right hc]

/-- The form of the data is the function. -/
theorem formOfDataL_dataOf (hSb : bondsOf (S := S) e T ⊆ bO S n) (B : T → LieSpace hG) :
    formOfDataL S n (bondsOf e T) (A.dataOf e T B) = formOf e T B := by
  funext μ z
  by_cases hb : ((μ, z) : Bd S n) ∈ bondsOf e T
  · exact (formOfDataL_of_mem (Nat.lt_of_succ_le hj) hSb _ (b := (μ, z)) hb).trans (A.lif_of_key _ (b := (μ, z)) rfl)
  · exact (formOfDataL_of_not _ (b := (μ, z)) hb).trans (formOf_of_notMem e B hb).symm

/-- A function on `T` is determined by its data. -/
theorem dataOf_injective (hSb : bondsOf (S := S) e T ⊆ bO S n) {B : T → LieSpace hG} (h : A.dataOf e T B = 0) : B = 0 := by
  have h1 : formOf (S := S) e T B = 0 := (A.formOfDataL_dataOf e hSb B).symm.trans
    ((congrArg (formOfDataL S n (bondsOf e T)) h).trans (map_zero (formOfDataL (N := N) S n (bondsOf e T))))
  funext b
  refine LieSpace.val_injective ?_
  rw [Pi.zero_apply, map_zero, ← WilsonLoop.lieForm_apply_of_mem B (μ := b.1.1) (x := b.1.2) b.2, ← cast_formOf (S := S) e B, h1]
  exact congrFun (congrFun (map_zero (Form1.castₗ (N := N) e)) _) _

variable {d : StepForms hG (L * m)} {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

/-- **The polar form of the form of the unit lattice is `⟨B, Γ_S B'⟩`.** -/
theorem associated_unitRealForm (hL : IsFormLink hG e ΩD d Φ.U Φ.J σ) (hSb : bondsOf (S := S) e T ⊆ bStarO S n) (h : A.Bg (bondsOf e T) Φ σ)
    (B B' : T → LieSpace hG) : QuadraticMap.associated (unitRealForm hG d T) B B' =
      formB (A.dataOf e T B) (GB hG ΩD Φ σ (bondsOf e T) (A.dataOf e T B')) := by
  have hO : bondsOf (S := S) e T ⊆ bO S n := fun b hb => (hSb hb).1
  have hz : ∀ B : T → LieSpace hG, ∀ b ∉ bStarO S n, formOf (S := S) e T B b.1 b.2 = 0 := fun B b hb =>
    formOf_of_notMem e B fun hb' => hb (hSb hb')
  have hp : ∀ B B' : T → LieSpace hG, unitBil hG S n ΩD Φ.U Φ.J σ (σ.Cmap (formOf e T B)) (σ.Cmap (formOf e T B')) =
      (formB (A.dataOf e T B) (GB hG ΩD Φ σ (bondsOf e T) (A.dataOf e T B')) : ℂ) := fun B B' => by
    rw [← sum_ntr_eq_formB ((mem_realOn hG).1 (A.dataOf_mem e B)).2 (h.real _ (A.dataOf_mem e B')), ← A.formOfDataL_dataOf e hO B,
      ← A.formOfDataL_dataOf e hO B']
    exact (gammaS_pair hG (Nat.lt_of_succ_le hj) ΩD Φ.U Φ.J σ hO ((mem_realOn hG).1 (A.dataOf_mem e B)).2 _).symm
  have hs : formB (A.dataOf e T B') (GB hG ΩD Φ σ (bondsOf e T) (A.dataOf e T B)) =
      formB (A.dataOf e T B) (GB hG ΩD Φ σ (bondsOf e T) (A.dataOf e T B')) := by
    rw [formB_symm, h.symm _ (A.dataOf_mem e B) _ (A.dataOf_mem e B')]
  unfold unitRealForm
  rw [WilsonLoop.associated_lieQuadForm d.isSymm, ← cast_formOf (S := S) e B, ← cast_formOf (S := S) e B', hL.proj _ (hz B),
    hL.proj _ (hz B'), hL.form _ _ (hL.cmap _ (hz B)) (hL.cmap _ (hz B')), hp, hp, hs]
  rw [← two_mul, inv_mul_cancel_left₀ two_ne_zero, Complex.ofReal_re]

/-- The form of the unit lattice is positive definite. -/
theorem posDef_unitRealForm (hL : IsFormLink hG e ΩD d Φ.U Φ.J σ) (hSb : bondsOf (S := S) e T ⊆ bStarO S n) (h : A.Bg (bondsOf e T) Φ σ) :
    (unitRealForm hG d T).PosDef := fun B hB => by
  have h1 : unitRealForm hG d T B = QuadraticMap.associated (unitRealForm hG d T) B B := (QuadraticMap.associated_eq_self_apply ℝ _ B).symm
  rw [h1, A.associated_unitRealForm e hL hSb h, ← h.symm _ (A.dataOf_mem e B) _ (A.dataOf_mem e B)]
  exact h.pos _ (A.dataOf_mem e B) fun h0 => hB (A.dataOf_injective e (fun b hb => (hSb hb).1) h0)

/-- The data of an outer field which vanishes at the inner bonds are data off the inner bonds. -/
theorem restrBonds_outerSet_dataOf (hTT : T' ⊆ T) (hT : bondsOf (S := S) e T = bStarO S n) {B : T → LieSpace hG} (hB : ∀ b : T, b.1 ∈ T' → B b = 0) :
    restrBonds (ulpS S mw hmw hC (bStarO S n \ bondsOf e T')) (A.dataOf e T B) = A.dataOf e T B := funext fun c => by
  have hf : A.dataOf e T B ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)) := hT ▸ A.dataOf_mem e B
  rw [restr_apply]
  split_ifs with hc
  · rfl
  · by_cases hc' : c ∈ ulpS S mw hmw hC (bStarO S n)
    · obtain ⟨b, hb, hk⟩ := hc'
      have hb' : b ∈ bondsOf (S := S) e T' := by
        by_contra hb'; exact hc ⟨b, ⟨hb, hb'⟩, hk⟩
      rw [show A.dataOf e T B c = _ from A.lif_of_key _ hk, formOf_of_mem e B (hTT hb' : b ∈ bondsOf (S := S) e T), hB ⟨_, hTT hb'⟩ hb', map_zero]
    · rw [← ((mem_realOn hG).1 hf).1, restr_apply, ite_eq_right hc']

/-- **The mean of `lem:gaussian-splitting` is the mean of `lem:localised-mean`**, for an outer field which vanishes at the inner bonds. -/
theorem isInnerMean_dataOf (hL : IsFormLink hG e ΩD d Φ.U Φ.J σ) (hTT : T' ⊆ T) (hT : bondsOf (S := S) e T = bStarO S n)
    (h : A.Bg (bondsOf e T') Φ σ) (h' : A.Bg (bStarO S n) Φ σ) {B : T → LieSpace hG} (hB : ∀ b : T, b.1 ∈ T' → B b = 0) :
    IsInnerMean (ΩD := ΩD) hG (bondsOf e T') Φ σ (A.dataOf e T B) (A.dataOf e T' (unitInnerMean hG d hTT B)) := by
  have hsub : bondsOf (S := S) e T' ⊆ bStarO S n := fun b hb => hT ▸ (hTT hb : b ∈ bondsOf (S := S) e T)
  have hO : bondsOf (S := S) e T' ⊆ bO S n := fun b hb => (hsub hb).1
  have ha := A.dataOf_mem e (T := T') (unitInnerMean hG d hTT B)
  have hf : A.dataOf e T B ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)) := hT ▸ A.dataOf_mem e B
  obtain ⟨Sq, hSq, -⟩ := bg_ops A h hsub
  have hres := A.restrBonds_outerSet_dataOf e hTT hT hB
  refine ⟨fun c => (GaugeGroup.mem_lie_iff.1 (((mem_realOn hG).1 ha).2 c)).1, ((mem_realOn hG).1 ha).1, ?_⟩
  rw [hres]
  obtain ⟨R, hR⟩ : ∃ R, R = restrBonds (ulpS S mw hmw hC (bondsOf e T')) (GB hG ΩD Φ σ (bStarO S n) (A.dataOf e T B)) := ⟨_, rfl⟩
  rw [← hR]
  have hRm : R ∈ realOn hG (ulpS S mw hmw hC (bondsOf e T')) := (mem_realOn hG).2 ⟨by rw [hR]; exact restr_twice _ _, fun c => by
    rw [hR, restr_apply]; split_ifs; exacts [h'.real _ hf c, G.zero_mem_lie]⟩
  have hD := (realOn hG (ulpS S mw hmw hC (bondsOf e T'))).sub_mem (hSq _ ha) hRm
  obtain ⟨x, hx⟩ := A.exists_dataOf e hO hD
  -- the difference is orthogonal to itself
  have e1 : formB (A.dataOf e T' x) (GB hG ΩD Φ σ (bondsOf e T') (A.dataOf e T' (unitInnerMean hG d hTT B))) =
      formB (A.dataOf e T' x) (GB hG ΩD Φ σ (bStarO S n) (A.dataOf e T B)) := by
    have hpd := A.posDef_unitRealForm e hL hsub h
    have h1 := QuadraticForm.associated_comp_schurShift (Q := unitRealForm hG d T) (ι := (extendFluct hG hTT : (T' → LieSpace hG) →ₗ[ℝ] T → LieSpace hG))
      (by rw [WilsonLoop.unitRealForm_comp_extendFluct d hTT]; exact hpd.nondegenerate_associated) B x
    rw [WilsonLoop.unitRealForm_comp_extendFluct d hTT] at h1
    have h2 := A.associated_unitRealForm e hL hsub h (unitInnerMean hG d hTT B) x
    have h3 := A.associated_unitRealForm e (T := T) hL hT.le (hT ▸ h') B (extendFluct hG hTT x)
    have h4 : A.dataOf e T (extendFluct hG hTT x) = A.dataOf e T' x := congrArg (fun X => A.lif (Form1.cast e.symm X)) (WilsonLoop.lieForm_extendFluct hTT x)
    rw [hT, h4] at h3
    have hx' : A.dataOf e T' x ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)) := h4 ▸ (hT ▸ A.dataOf_mem e (T := T) (extendFluct hG hTT x))
    rw [formB_symm, h.symm _ ha _ (A.dataOf_mem e x), ← h2, formB_symm (A.dataOf e T' x), h'.symm _ hf _ hx', ← h3]
    exact h1
  have e2 : formB (A.dataOf e T' x) R = formB (A.dataOf e T' x) (GB hG ΩD Φ σ (bStarO S n) (A.dataOf e T B)) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hR, restr_apply]
    split_ifs with hc
    · rfl
    · rw [show A.dataOf e T' x c = 0 by rw [← ((mem_realOn hG).1 (A.dataOf_mem e x)).1, restr_apply, ite_eq_right hc]]
      simp
  by_contra hne
  have h0 := formB_self_pos (sub_ne_zero.2 hne)
  have e3 := formB_add_left (GB hG ΩD Φ σ (bondsOf e T') (A.dataOf e T' (unitInnerMean hG d hTT B)) - R) R (A.dataOf e T' x)
  rw [sub_add_cancel, formB_symm _ (A.dataOf e T' x), e1, formB_symm R, e2, hx] at e3
  linarith only [h0, e3]

/-! ### The Lebesgue integral -/

/-- The bonds of `T` and the bonds of the layers which carry them. -/
def bondEquiv (hSb : bondsOf (S := S) e T ⊆ bO S n) : T ≃ {c : LBond (TT) // c ∈ A.uS (bondsOf e T)} :=
  have hmem : ∀ b : T, ((b.1.1, b.1.2.cast e.symm) : Bd S n) ∈ bondsOf e T := fun b => by
    show (b.1.1, (b.1.2.cast e.symm).cast e) ∈ T
    rw [Site.cast_cast]; exact b.2
  Equiv.ofBijective (fun b => ⟨⟨key S n (b.1.1, b.1.2.cast e.symm), isLayerBond_bO (Nat.lt_of_succ_le hj) (hSb (hmem b))⟩, _, hmem b, rfl⟩)
    ⟨fun b b' h => by
      have h1 := key_injective (Nat.le_of_succ_le hj) (congrArg (fun c => c.1.1) h)
      refine Subtype.ext (Prod.ext (show b.1.1 = b'.1.1 from congrArg (fun p : Bd S n => p.1) h1) ?_)
      have h2 := congrArg (fun p : Bd S n => p.2.cast e) h1
      dsimp only at h2
      rwa [Site.cast_cast, Site.cast_cast] at h2,
    fun c => by
      obtain ⟨c, b, hb, hk⟩ := c
      refine ⟨⟨_, hb⟩, Subtype.ext (Subtype.ext (Eq.trans ?_ hk))⟩
      show key S n (b.1, (b.2.cast e).cast e.symm) = key S n b
      rw [Site.cast_cast]; rfl⟩

/-- **The Lebesgue integral over the functions on `T`** in the coordinates of the data on the bonds of the layers. -/
theorem integral_dataOf (hSb : bondsOf (S := S) e T ⊆ bO S n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Fu : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) → E) : ∫ B : T → LieSpace hG, Fu (A.dataOf e T B) =
      ∫ x : EuclideanSpace ℝ (Cix hG (A.uS (bondsOf e T))), Fu (cvec hG (A.uS (bondsOf e T)) (cV (WithLp.ofLp x))) := by
  obtain ⟨ε, hε⟩ : ∃ ε : (_ : T) × Fin (Module.finrank ℝ (HS hG)) ≃ Cix hG (A.uS (bondsOf e T)),
      ε = (Equiv.sigmaEquivProd _ _).trans ((A.bondEquiv e hSb).prodCongr (Equiv.refl _)) := ⟨_, rfl⟩
  have p1 := WilsonLoop.measurePreserving_piOrthonormalCoords (T := T) (LieSpace.hsOrthonormalBasis hG)
  have p2 := volume_measurePreserving_piCongrLeft (fun _ : Cix hG (A.uS (bondsOf e T)) => ℝ) ε
  have p3 := PiLp.volume_preserving_toLp (Cix hG (A.uS (bondsOf e T)))
  have hp := p3.comp (p2.comp p1)
  have hemb := (MeasurableEquiv.toLp 2 (Cix hG (A.uS (bondsOf e T)) → ℝ)).measurableEmbedding.comp
    ((MeasurableEquiv.piCongrLeft (fun _ : Cix hG (A.uS (bondsOf e T)) => ℝ) ε).measurableEmbedding.comp
      (piOrthonormalCoords T (LieSpace.hsOrthonormalBasis hG)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)) (hp.integral_comp hemb fun x =>
    Fu (cvec hG (A.uS (bondsOf e T)) (cV (WithLp.ofLp x))))
  refine congrArg Fu (funext fun c => ?_)
  by_cases hc : c ∈ A.uS (bondsOf e T)
  · obtain ⟨b, hb⟩ := (A.bondEquiv e hSb).surjective ⟨c, hc⟩
    have hk : key S n (b.1.1, b.1.2.cast e.symm) = c.1 := congrArg (fun c => c.1.1) hb
    refine Eq.trans ?_ (cvec_of_mem hG _ ⟨c, hc⟩).symm
    have hx : ∀ a, (MeasurableEquiv.piCongrLeft (fun _ : Cix hG (A.uS (bondsOf e T)) => ℝ) ε)
        (piOrthonormalCoords T (LieSpace.hsOrthonormalBasis hG) B) (⟨c, hc⟩, a) = (LieSpace.hsOrthonormalBasis hG).repr (B b) a := fun a => by
      have h1 : (⟨c, hc⟩, a) = ε ⟨b, a⟩ := by rw [hε]; exact Prod.ext hb.symm rfl
      rw [h1]
      exact (Equiv.piCongrLeft_apply_apply (fun _ : Cix hG (A.uS (bondsOf e T)) => ℝ) ε _ _).trans (WilsonLoop.piOrthonormalCoords_apply _ _ _)
    have h2 : A.dataOf e T B c = LieSpace.val (B b) := by
      refine (A.lif_of_key _ hk).trans ((formOf_apply e B _).trans ?_)
      show lieForm hG T B b.1.1 ((b.1.2.cast e.symm).cast e) = _
      rw [Site.cast_cast]
      exact WilsonLoop.lieForm_apply_of_mem B b.2
    rw [h2]
    conv_lhs => rw [← (LieSpace.hsOrthonormalBasis hG).sum_repr (B b), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, LieSpace.val_hsOrthonormalBasis, ← hx a]
    exact (Complex.coe_smul _ _).symm
  · refine Eq.trans ?_ (cvec_of_notMem hG _ hc).symm
    rw [← ((mem_realOn hG).1 (A.dataOf_mem e B)).1, restr_apply, ite_eq_right hc]

end ActStep

end WalkFamilies
end CoreLean

end
