module

public import CoreLean.WilsonLoop.Core.PotentialsAtZero
public import CoreLean.WilsonLoop.Core.ReadInner
public import CoreLean.WilsonLoop.Core.RegionInner
public import CoreLean.WilsonLoop.Core.StepMissingRegion

@[expose] public section

/-!
# The numbers `P(X)` outside the region

Core, the proof of `thm:step-density` (`BALABAN_CORE.tex`): the number `P(X)` of a set `X` which does not meet `Ω_{n+1}` vanishes, since every term of it reads the outer field or the inner region.

* `RegionObjs.Vr_eq_zero`: the potentials of the old terms vanish at the sets at whose bonds the outer field vanishes.
* `RegionObjs.outside_eq`: **`P(X) = 0` for a set `X` which does not meet `Ω_{n+1}`.**
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

section Notation

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => refStep T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => stepLabel T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "kR" => C.R (n + 1) / 8 + 1
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒮" => fun y : goodFields f hT Ω R Λ t' Q => fieldStep hT y.1

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

variable (hba : ba.IsGood)

/-- **The potentials of the old terms vanish at the sets at whose bonds the outer field vanishes.** -/
theorem Vr_eq_zero (i : o.Inner) {Y : Finset (scaleGrid (S₀).seqDom n).Idx}
    (hY : ∀ c : LBond ba.walk, WalkFamilies.cm c ∈ cubeSet ba.A.cubes Y → ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1)) c = 0) :
    o.Vr i y Y (Ao y) = 0 := by
  have hu := ba.nums
  have hL := ba.fifteen_le
  have h3L : 3 * C.L ≤ C.L ^ 𝒲.𝔫.mw := by
    have h1 : C.L * C.L ≤ C.L ^ 𝒲.𝔫.mw := by rw [← pow_two]; exact Nat.pow_le_pow_right C.L_pos (le_trans (by norm_num) hu.mw_ge)
    exact (Nat.mul_le_mul_right C.L (le_trans (by norm_num) hL)).trans h1
  have hlev : ∀ l, 4 * hS (S₀).seqDom + 4 ≤ nn (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k l := fun l => by
    have h1 : 2 * hS (S₀).seqDom + 1 = C.L := (SequenceAverages.L_eq (S₀).seqDom).symm
    have h2 : C.L ^ C.mT ≤ C.L ^ ((S₀).seqDom.mT + ((S₀).seqDom.k - l)) := Nat.pow_le_pow_right C.L_pos (Nat.le_add_right _ _)
    have h3 := 𝒲.wide
    have h4 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    unfold nn
    rw [h1]
    omega
  -- the outer field vanishes at the bonds of `Y`
  have hA : ∀ μ z, levelPoint (S₀).seqDom n z ∈ gset (S₀).seqDom n Y → levelPoint (S₀).seqDom n (z + unit _ μ) ∈ gset (S₀).seqDom n Y → Ao y μ z = 0 := fun μ z hz _ => by
    by_cases hb : ((μ, z) : Bd (S₀).seqDom n) ∈ WalkFamilies.bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ)
    · have hb' : ((μ, z) : Bd (S₀).seqDom n) ∈ bO (S₀).seqDom n := by
        have h1 := hb
        rw [HistoryTests.BoundaryChangeStep.bondsOf_outerBonds] at h1
        exact h1.1.1
      have hc := hY (WalkFamilies.lbOf (Nat.lt_of_succ_le ba.hj) (μ, z) hb') ?_
      · exact (ba.A.lif_of_key (Ao y) (b := (μ, z)) (c := WalkFamilies.lbOf (Nat.lt_of_succ_le ba.hj) (μ, z) hb') rfl).symm.trans hc
      · have e : WalkFamilies.cm (WalkFamilies.lbOf (Nat.lt_of_succ_le ba.hj) (μ, z) hb' : LBond ba.walk) = SFCov.ups (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n z :=
          cm_of_key (S := (S₀).seqDom) (hmw := ba.hmw) (hC := ba.hC) (b := (μ, z)) ba.hj rfl
        have k : SFCov.ups (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n z ∈ cubeSet ba.A.cubes Y :=
          (ef_mem_gset_iff (Nat.le_of_succ_le ba.hj)).1 (Set.mem_of_eq_of_mem (ef_ups (Nat.le_of_succ_le ba.hj) z) hz)
        exact Set.mem_of_eq_of_mem e k
    · exact ActStep.formOf_of_notMem (S₀).size_eq _ hb
  have : Fact ((walkSeq (o.geo ω₀).S n 𝒲.𝔫.mw ba.hmw ba.hC).IsWide (o.geo ω₀).ΩD) := ⟨isWide_oldSeq (S := (o.geo ω₀).S) n (o.geo ω₀).isWide⟩
  have hhS : 1 ≤ hS (S₀).seqDom := by
    have h1 : 2 * hS (S₀).seqDom + 1 = C.L := (SequenceAverages.L_eq (S₀).seqDom).symm
    omega
  have hz : ∀ g : ℝ, rowsQ (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC (S₀).P.hG (i.O y).σ.cset (i.O y).σ.bset 𝒲.𝔫.rM g (Quad.move (o.Dy y).U (bgV (S₀).P.hG ba.walk (o.Dy y).U)) 0 = 0 := fun g =>
    rowsQ_zero (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC (S₀).P.hG (i.O y).σ hhS (S₀).seqDom.one_le_mT (Nat.lt_of_succ_le ba.hj) 𝒲.rn.rM_pos g _ ((i.O y).σ_ref.trans (congrArg (fun V => averaged (S₀).seqDom V n) (i.O y).bg.conf.symm))
  unfold Vr HistoryTests.BoundaryChangeStep.densityRest
  refine (congrArg₂ (fun a b : ℂ => a + b) (congrArg₂ (fun a b : ℂ => a + b) ?_ ?_) ?_).trans ((add_zero _).trans (add_zero _))
  · exact constituentPot_eq_zero_of_field (S := (S₀).seqDom) (ΩD := (S₀).seqDom.collarDomain) (O := i.O y) h3L (by norm_num : 8 ≤ 27) hlev (hz _) hA _ _
  · exact constituentPot_eq_zero_of_field (S := (S₀).seqDom) (ΩD := (S₀).seqDom.collarDomain) (O := i.O y) h3L (by norm_num : 8 ≤ 27) hlev (hz _) hA _ _
  · exact reachPot_eq_zero_of_field (S := (S₀).seqDom) (ΩD := (S₀).seqDom.collarDomain) (O := i.O y) h3L (by norm_num : 8 ≤ 27) hlev (hz _) hA _ _

include hQ hba in
/-- **`P(X) = 0` for a set `X` which does not meet `Ω_{n+1}`** (Core, the proof of `thm:step-density`). -/
theorem outside_eq (i : o.Inner) (hi : o.IsGoodInner i) (hP : ∀ y, o.IsInnerPot i y) {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X)
    (hXΩ : Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (Ω : Finset _))) : o.polymer i hP y X = 0 := by
  have hm : ¬ MeetsC ba.Λ' (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx) :=
    HistoryTests.BoundaryChangeStep.not_meetsC_of_disjoint (S := (S₀)) ba.hj h.Λ_sub_shrink ba.mem_Λ' hXΩ
  refine HistoryTests.BoundaryChangeStep.stepPolymer_eq_zero_of_disjoint (S := fieldStep h.split.reference y.1) (Λ := Λ) ba.A h.Λ_sub_shrink (Λ₀ := ba.Λ₀) (Λ' := ba.Λ') ba.gset_Λ₀ hXΩ
    (ActStep.Em_eq_zero ba.A _ _ _ _ hX.nonempty hm) (FluctStep.detPolymer_eq_zero (i.X y) 𝒲.Br_eq fun x hx hx' => hm ⟨x, hx, hx'⟩)
    (fun Y => o.Vb y Y (Ao y)) (stepTermAout y.1) fun Y hY _ hd => ?_
  exact ⟨o.Vr_eq_zero (h := h) y i (hd _), ba.A.tailOuterPot_eq_zero ba.γr_nonneg ba.innerSet_subset ((hi.bg y _ ba.innerSet_subset).good.1.mono (Set.subset_univ _)) (hd _), hi.zero y Y hY hd⟩

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
