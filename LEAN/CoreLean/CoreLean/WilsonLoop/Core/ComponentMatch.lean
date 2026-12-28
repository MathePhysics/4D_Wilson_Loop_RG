module

public import CoreLean.WilsonLoop.Core.StepWeightFactor
public import CoreLean.WilsonLoop.Core.StepComponentCubes
public import CoreLean.WilsonLoop.Core.WeightChangePotentials
public import CoreLean.WilsonLoop.Core.StepOuterSmall

@[expose] public section

/-!
# The Components of the Weights in Two Descriptions

The potentials of the weights use the components of the outer bonds only through the question which outer bonds have the same component, and through the neighbourhoods of the components.
The components of `Z_{n+1}` as sets of cubes of `π_{n+1}` and as sets of cubes of `𝗋_{n+1}` give the same potentials.

* `ActStep.cutPot_comp`, `ActStep.uncutPot_comp`, `ActStep.changePot_comp`: the potentials for two descriptions of the components.
* `CoreTerm.compCubes_outerComp`: the cubes of `𝗋_{n+1}` of the component of an outer bond.
* `CoreTerm.outerComp_eq_iff`: two outer bonds have the same component in both descriptions.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

namespace ActStep

/-- Two conditions which are equivalent select the same value, for every choice of the decisions. -/
theorem ite_eq_of_iff {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) (x y : α) : @ite α p dp x y = @ite α q dq x y := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.2 hq)]

/-- A value which vanishes, selected by a condition. -/
theorem ite_zero_of_eq {α : Type*} [Zero α] {p : Prop} {dp : Decidable p} {x : α} (h : x = 0) : @ite α p dp x 0 = 0 := by
  rw [h, ite_self]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}
  {κ₁ κ₂ : Type*} {comp : LBond (walkSeq S n mw hmw hC) → κ₁} {comp' : LBond (walkSeq S n mw hmw hC) → κ₂}
  {Yc : κ₁ → Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))} {Yc' : κ₂ → Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
  (hcomp : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, (comp c' = comp c ↔ comp' c' = comp' c)) (hY : ∀ c ∈ A.outerSet Sb, Yc (comp c) = Yc' (comp' c))

include hcomp hY

/-- The cut terms of the component of an outer bond. -/
theorem cutK_comp {c : LBond (walkSeq S n mw hmw hC)} (hc : c ∈ A.outerSet Sb) (ι : A.outerI Sb) (Φ : Quad (walkSeq S n mw hmw hC) N) (f : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) :
    A.cutK Sb comp Yc (comp c) ι Φ f = A.cutK Sb comp' Yc' (comp' c) ι Φ f := by
  have e : A.outerK Sb ι Φ (restrBonds (if (A.outerω Sb ι).X ⊆ Yc (comp c) then {c' | comp c' ≠ comp c} else Set.univ) f) =
      A.outerK Sb ι Φ (restrBonds (if (A.outerω Sb ι).X ⊆ Yc' (comp' c) then {c' | comp' c' ≠ comp' c} else Set.univ) f) := by
    refine (A.outerK_restr ι Φ _).symm.trans (Eq.trans (congrArg (fun g => A.outerK Sb ι Φ g) (funext fun c' => ?_)) (A.outerK_restr ι Φ _))
    rw [hY c hc]
    refine (restr_apply _ _ _).trans (Eq.trans ?_ (restr_apply _ _ _).symm)
    by_cases h : c' ∈ A.outerSet Sb
    · rw [ite_eq_left h, ite_eq_left h, restr_apply, restr_apply]
      by_cases h1 : (A.outerω Sb ι).X ⊆ Yc' (comp' c)
      · rw [ite_eq_left h1, ite_eq_left h1]
        exact ite_eq_of_iff (not_congr (hcomp c hc c' h)) _ _
      · rw [ite_eq_right h1, ite_eq_right h1]
    · rw [ite_eq_right h, ite_eq_right h]
  funext c'
  refine (congrArg (fun g : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ => restrBonds {c' | comp c' = comp c} g c') e).trans ?_
  refine (restr_apply _ _ _).trans (Eq.trans ?_ (restr_apply _ _ _).symm)
  by_cases h : c' ∈ A.outerSet Sb
  · exact ite_eq_of_iff (hcomp c hc c' h) _ _
  · exact (ite_zero_of_eq (A.outerK_off ι Φ _ h)).trans (ite_zero_of_eq (A.outerK_off ι Φ _ h)).symm

/-- The terms of the walks which stay near the component of an outer bond. -/
theorem stayK_comp {c : LBond (walkSeq S n mw hmw hC)} (hc : c ∈ A.outerSet Sb) (ι : A.outerI Sb) (Φ : Quad (walkSeq S n mw hmw hC) N) (f : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) :
    A.stayK Sb comp Yc (comp c) ι Φ f = A.stayK Sb comp' Yc' (comp' c) ι Φ f := by
  have e : A.outerK Sb ι Φ (restrBonds (if (A.outerω Sb ι).X ⊆ Yc (comp c) then {c' | comp c' = comp c} else ∅) f) =
      A.outerK Sb ι Φ (restrBonds (if (A.outerω Sb ι).X ⊆ Yc' (comp' c) then {c' | comp' c' = comp' c} else ∅) f) := by
    refine (A.outerK_restr ι Φ _).symm.trans (Eq.trans (congrArg (fun g => A.outerK Sb ι Φ g) (funext fun c' => ?_)) (A.outerK_restr ι Φ _))
    rw [hY c hc]
    refine (restr_apply _ _ _).trans (Eq.trans ?_ (restr_apply _ _ _).symm)
    by_cases h : c' ∈ A.outerSet Sb
    · rw [ite_eq_left h, ite_eq_left h, restr_apply, restr_apply]
      by_cases h1 : (A.outerω Sb ι).X ⊆ Yc' (comp' c)
      · rw [ite_eq_left h1, ite_eq_left h1]
        exact ite_eq_of_iff (hcomp c hc c' h) _ _
      · rw [ite_eq_right h1, ite_eq_right h1]
    · rw [ite_eq_right h, ite_eq_right h]
  funext c'
  refine (congrArg (fun g : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ => restrBonds {c' | comp c' = comp c} g c') e).trans ?_
  refine (restr_apply _ _ _).trans (Eq.trans ?_ (restr_apply _ _ _).symm)
  by_cases h : c' ∈ A.outerSet Sb
  · exact ite_eq_of_iff (hcomp c hc c' h) _ _
  · exact (ite_zero_of_eq (A.outerK_off ι Φ _ h)).trans (ite_zero_of_eq (A.outerK_off ι Φ _ h)).symm

variable {f : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ c ∉ A.outerSet Sb, f c = 0)

include hf

/-- **The potentials of the cut walks for two descriptions of the components.** -/
theorem cutPot_comp (Y : Finset A.cubes.Idx) (Φ : Quad (walkSeq S n mw hmw hC) N) : A.cutPot Sb comp Yc Y Φ f = A.cutPot Sb comp' Yc' Y Φ f := by
  unfold cutPot linPair
  refine congrArg Neg.neg (sum_congr rfl fun c _ => ?_)
  by_cases hc : c ∈ A.outerSet Sb
  · refine congrArg (fun M => ntr (f c * M)) ?_
    unfold cutData walkPot
    exact congrArg (fun g : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ => (1 / 2 : ℂ) • g c) (tsum_congr fun ι => A.cutK_comp hcomp hY hc ι.1 Φ f)
  · rw [hf c hc, zero_mul, zero_mul]

/-- **The potentials of the uncut walks for two descriptions of the components.** -/
theorem uncutPot_comp (Y : Finset A.cubes.Idx) (Φ : Quad (walkSeq S n mw hmw hC) N) (Ψ : A.outerI Sb → Quad (walkSeq S n mw hmw hC) N)
    (u : A.outerI Sb → Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : A.uncutPot Sb comp Yc Y Φ Ψ u f = A.uncutPot Sb comp' Yc' Y Φ Ψ u f := by
  unfold uncutPot linPair
  refine congrArg Neg.neg (sum_congr rfl fun c _ => ?_)
  by_cases hc : c ∈ A.outerSet Sb
  · refine congrArg (fun M => ntr (f c * M)) ?_
    unfold uncutData uncutTerm
    refine congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (-(1 / 2) : ℂ) • M) (tsum_congr fun ι => ?_)
    rw [A.stayK_comp hcomp hY hc, A.stayK_comp hcomp hY hc]
  · rw [hf c hc, zero_mul, zero_mul]

/-- **The potentials of the change of the weights for two descriptions of the components.** -/
theorem changePot_comp {δ : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ} (hδ : ∀ c ∉ A.outerSet Sb, δ c = 0) (Y : Finset A.cubes.Idx) (Ψ : A.outerI Sb → Quad (walkSeq S n mw hmw hC) N)
    (u : A.outerI Sb → Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : A.changePot Sb comp Yc Y Ψ u f δ = A.changePot Sb comp' Yc' Y Ψ u f δ := by
  have key : ∀ {g g' : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ}, (∀ c ∉ A.outerSet Sb, g c = 0) →
      linPair g (A.weightData Sb comp Yc Ψ u g') Y = linPair g (A.weightData Sb comp' Yc' Ψ u g') Y := fun {g g'} hg => by
    unfold linPair
    refine congrArg Neg.neg (sum_congr rfl fun c _ => ?_)
    by_cases hc : c ∈ A.outerSet Sb
    · refine congrArg (fun M => ntr (g c * M)) ?_
      unfold weightData
      exact tsum_congr fun ι => congrArg (fun h : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ => Ad (u ι.1 (cm c)) (h c)) (A.stayK_comp hcomp hY hc ι.1 (Ψ ι.1) _)
    · rw [hg c hc, zero_mul, zero_mul]
  unfold changePot
  rw [key hδ, key hf]

end ActStep

end WalkFamilies

namespace WilsonLoop

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages Cubes CubeGrid Blocks

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw}

/-- An outer bond on the layers is given by an outer bond of the unit lattice. -/
theorem exists_outerBd {b : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)}
    (hb : b ∈ ulpS (refStep T Ω R Λ).seqDom mw hmw hC (bStarO (refStep T Ω R Λ).seqDom n \ (refStep T Ω R Λ).innerSet Λ)) :
    ∃ u, key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = b.1 := by
  obtain ⟨b', hb', e⟩ := hb
  have h1 := HistoryTests.BoundaryChangeStep.bondsOf_outerBonds (S := refStep T Ω R Λ) (Λ := Λ)
  have h2 : (b'.1, b'.2.cast (refStep_size_eq T Ω R Λ)) ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ := (Set.ext_iff.1 h1 b').2 hb'
  have h3 : outerBd T Ω R Λ ⟨_, h2⟩ = b' := Prod.ext rfl (Site.cast_symm_cast (refStep_size_eq T Ω R Λ) b'.2)
  exact ⟨⟨_, h2⟩, (congrArg (key (refStep T Ω R Λ).seqDom n) h3).trans e⟩

/-- The site of an outer bond lies within `a_n` of the first end of the bond. -/
theorem dinf_stepSite_le {b : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)} {u : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ}
    (hu : key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = b.1) :
    dinf ((cm b).cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0.symm) (stepSite Ω R Λ (.inr (.inr u))) ≤ C.L ^ n := by
  set D := (stepLabel T Ω R Λ).toDomainSeq with hD
  have h1 : (outerBd T Ω R Λ u).2 = (C.bondOfUnitBond n hk _ u).2.cast (D.cellNum_eq_nn hk.le) := by
    change u.1.2.cast _ = (u.1.2.cast _).cast _
    rw [Site.cast_cast]
  have hx : (cm b).cast D.size_eq_N0.symm = (C.cells n hk.le).centre (C.bondOfUnitBond n hk _ u).2 := by
    refine Scales.emb_injective ?_
    refine (D.ef_eq_emb _).symm.trans (Eq.trans ?_ (D.levelPoint_cast hk.le _))
    refine (BlockFormDirichlet.LayerBump.ef_initialFine _ b).trans ((congrArg (fun p => p.2.1) hu).symm.trans ?_)
    exact congrArg (RetainedGauge.levelPoint (refStep T Ω R Λ).seqDom n) h1
  rw [hx]
  unfold stepSite
  dsimp only
  split_ifs with h
  · exact dinf_centre_add_unit_le (g := C.cells n hk.le) _ _
  · rw [dinf_self]
    exact Nat.zero_le _

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛ1 : Λ ⊆ Cubes.shrink 1 (Ω : Finset _))

include hΛ hΛ1

/-- The component of an outer bond is that of its chosen end. -/
theorem outerComp_eq_compAt {b : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)}
    (hb : b ∈ ulpS (refStep T Ω R Λ).seqDom mw hmw hC (bStarO (refStep T Ω R Λ).seqDom n \ (refStep T Ω R Λ).innerSet Λ)) :
    (refStep T Ω R Λ).outerEnd Λ b ∈ (stepLabel T Ω R Λ).Z (n + 1) ∧ outerComp T Ω R Λ b = (stepLabel T Ω R Λ).compAt ((refStep T Ω R Λ).outerEnd Λ b) := by
  obtain ⟨u, hu⟩ := exists_outerBd hb
  obtain ⟨-, h2, h3⟩ := (refStep T Ω R Λ).outerEnd_spec hΛ1 hb
  have h4 : (refStep T Ω R Λ).outerEnd Λ b ∈ (stepLabel T Ω R Λ).Z (n + 1) := (Label.mem_step_Z _ T.hLR).2 (by rw [hΛ]; exact h2)
  refine ⟨h4, (outerComp_of_key hu).trans (Label.compAt_step_eq_of_dinf_le h4 (stepSite_mem_Z T hΛ (.inr (.inr u))) ?_)⟩
  have h5 := dinf_triangle ((refStep T Ω R Λ).outerEnd Λ b) ((cm b).cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0.symm) (stepSite Ω R Λ (.inr (.inr u)))
  have h6 := (dinf_comm _ _).trans_le h3
  have h7 := dinf_stepSite_le hu
  have h8 : 2 * C.L ^ n ≤ (C.r (n + 1) hk).side := by
    rw [C.r_side, pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.le_of_succ_le C.three_le_L).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))))
  omega

/-- **The cubes of `𝗋_{n+1}` of the component of an outer bond.** -/
theorem compCubes_outerComp {b : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)}
    (hb : b ∈ ulpS (refStep T Ω R Λ).seqDom mw hmw hC (bStarO (refStep T Ω R Λ).seqDom n \ (refStep T Ω R Λ).innerSet Λ)) :
    Label.compCubes (.ofCascade Ω R Λ) T.hLR (outerComp T Ω R Λ b) = (refStep T Ω R Λ).bondComp Λ b := by
  obtain ⟨h1, h2⟩ := outerComp_eq_compAt hΛ hΛ1 hb
  have h3 := Label.compAt_mem_largeComponents h1
  rw [h2]
  have h4 := touchComponent_eq_of_mem_touchComponents (Label.compCubes_mem h3) ((Label.cubeOf_mem_compCubes_iff h3 h1).2 rfl)
  rw [hΛ] at h4
  exact h4.symm

/-- **Two outer bonds have the same component in both descriptions.** -/
theorem outerComp_eq_iff {b b' : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)}
    (hb : b ∈ ulpS (refStep T Ω R Λ).seqDom mw hmw hC (bStarO (refStep T Ω R Λ).seqDom n \ (refStep T Ω R Λ).innerSet Λ))
    (hb' : b' ∈ ulpS (refStep T Ω R Λ).seqDom mw hmw hC (bStarO (refStep T Ω R Λ).seqDom n \ (refStep T Ω R Λ).innerSet Λ)) :
    outerComp T Ω R Λ b' = outerComp T Ω R Λ b ↔ (refStep T Ω R Λ).bondComp Λ b' = (refStep T Ω R Λ).bondComp Λ b := by
  constructor
  · intro h
    rw [← compCubes_outerComp hΛ hΛ1 hb, ← compCubes_outerComp hΛ hΛ1 hb', h]
  · intro h
    obtain ⟨h1, h2⟩ := outerComp_eq_compAt hΛ hΛ1 hb
    obtain ⟨h1', h2'⟩ := outerComp_eq_compAt hΛ hΛ1 hb'
    rw [h2, h2', Label.compAt_step_eq_iff _ T.hLR h1 h1', hΛ]
    refine (Finset.ext_iff.1 h _).1 (self_mem_touchComponent (mem_compl.2 fun h3 => ?_))
    exact ((Label.mem_step_Z _ T.hLR).1 h1') (by rw [hΛ]; exact mem_unionSites.2 h3)

end CoreTerm

end WilsonLoop

end CoreLean

end
