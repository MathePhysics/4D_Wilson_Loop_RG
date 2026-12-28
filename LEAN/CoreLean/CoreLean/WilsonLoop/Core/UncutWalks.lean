module

public import CoreLean.WilsonLoop.Core.ComponentWeightBound
public import CoreLean.AnalyticSeries

@[expose] public section

/-!
# The uncut walks of the outer weight

Core `lem:component-weight`(iv), the terms `𝐍^u(Y; q, A)` of the walks which stay in the neighbourhood of a component: for each of them the difference
between the term at the configuration `U_ι(q)`, conjugated by the matrices `τ_x(𝐔)⁻¹w_q(x)`, and the term at the pair `q` itself. The two quadruples are
joined by a chain of moves (`WalkMove`), whose cost is of the order of the regularity constant of the pair.

* `ActStep.uncutTerm`: the kernel `f_ι(q)` of `eq:uncut-kernel`; `ActStep.norm_uncutTerm_le`: `eq:uncut-pair`.
* `ActStep.uncutPot`: the potentials; `ActStep.sum_uncutPot`: with the cut walks they add up to the remainder `𝔕` at the background;
  `ActStep.uncutPot_congr`, `ActStep.uncutPot_gauge`, `ActStep.uncutPot_analytic`, `ActStep.norm_uncutPot_le`: the locality, the invariance, the
  holomorphy, and the bound.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem Quad.EqOn.refl {S : SeqDom} (Φ : Quad S N) (X : Set (Site (SequenceAverages.N0 S))) : Φ.EqOn Φ X :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n)) {κc : Type*} (comp : LBond (TT) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 (TT))))

/-- **The term of an uncut walk** (Core, `eq:uncut-kernel`): the term at the quadruple `Ψ`, conjugated by the matrices `u`, minus the term at `Φ`. -/
def uncutTerm (X : κc) (ι : A.outerI Sb) (Φ Ψ : Quad (TT) N) (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond (TT) → Mat)
    (c : LBond (TT)) : Mat :=
  Ad (u (cm c)) (A.stayK Sb comp Yc X ι Ψ (fun c' => Ad (u (cm c'))⁻¹ (f c')) c) - A.stayK Sb comp Yc X ι Φ f c

/-- **What the terms with the domain `Y` use of the quadruples `Ψ_ι` and the matrices `u_ι`**: for a walk which stays, `Ψ_ι` is admissible on the set of
the walk, a chain of moves of the cost `ε` leads to it from `Φ`, and the adjoint actions of `u_ι` are `η`-close to the identity there. -/
def IsUncut (Y : Finset A.cubes.Idx) (Φ : Quad (TT) N) (Ψ : A.outerI Sb → Quad (TT) N)
    (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ε η : ℝ) : Prop :=
  ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
    Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι) ∧
      WalkMove A.hD F.RW hG (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ (Ψ ι) ε ∧
      ∀ x ∈ (A.outerω Sb ι).X, ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (u ι x) Z - Z‖ ≤ η * ‖Z‖ ∧ ‖Ad (u ι x)⁻¹ Z - Z‖ ≤ η * ‖Z‖

/-- The data at `Y` whose pairing with the outer field is the potential. -/
def uncutData (Φ : Quad (TT) N) (Ψ : A.outerI Sb → Quad (TT) N) (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (f : LBond (TT) → Mat) (Y : Finset A.cubes.Idx) (c : LBond (TT)) : Mat :=
  (-(1 / 2) : ℂ) • ∑' ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y}, A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f c

/-- **The potentials `𝐍^u(Y; q, A)` of the uncut walks.** -/
def uncutPot (Y : Finset A.cubes.Idx) (Φ : Quad (TT) N) (Ψ : A.outerI Sb → Quad (TT) N)
    (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond (TT) → Mat) : ℂ :=
  linPair f (A.uncutData Sb comp Yc Φ Ψ u f) Y

/-- **The part of `Y` which the uncut walks read**: the union of the sets of the walks with the domain `Y` which stay in the neighbourhood of a component. -/
def uncutSet (Y : Finset A.cubes.Idx) : Set (Site (SequenceAverages.N0 (TT))) :=
  {x | ∃ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y ∧ (A.outerω Sb ι).X ⊆ Yc X ∧ x ∈ (A.outerω Sb ι).X}

variable {Sb} {comp Yc}

theorem subset_uncutSet {Y : Finset A.cubes.Idx} {ι : A.outerI Sb} {X : κc} (hι : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y) (hX : (A.outerω Sb ι).X ⊆ Yc X) :
    (A.outerω Sb ι).X ⊆ A.uncutSet Sb Yc Y := fun _ hx => ⟨ι, X, hι, hX, hx⟩

theorem uncutSet_subset {Y : Finset A.cubes.Idx} : A.uncutSet Sb Yc Y ⊆ cubeSet A.cubes Y := fun _ ⟨ι, _, hι, _, hx⟩ =>
  dom_X_subset (⟨ι, hι⟩ : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y}) hx

theorem uncutSet_subset_walkZone {Y : Finset A.cubes.Idx} : A.uncutSet Sb Yc Y ⊆ walkZone A.hD F.RW := fun _ ⟨ι, _, _, _, hx⟩ =>
  (A.outerω Sb ι).X_sub_walkZone hx

/-- The terms of the walks which leave the neighbourhood of the component are not among the terms which stay. -/
theorem stayK_of_not {X : κc} {ι : A.outerI Sb} (hX : ¬ (A.outerω Sb ι).X ⊆ Yc X) (Φ : Quad (TT) N) : A.stayK Sb comp Yc X ι Φ = 0 :=
  ContinuousLinearMap.ext fun f => by
    show restrBonds {c | comp c = X} (A.outerK Sb ι Φ (restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c = X} else ∅) f)) = 0
    have h2 : restrBonds (∅ : Set (LBond (TT))) f = 0 := funext fun c' => by rw [restr_apply]; exact ite_eq_right (Set.notMem_empty _)
    rw [ite_eq_right hX, h2, map_zero, map_zero]

theorem uncutTerm_of_not {X : κc} {ι : A.outerI Sb} (hX : ¬ (A.outerω Sb ι).X ⊆ Yc X) (Φ Ψ : Quad (TT) N)
    (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    A.uncutTerm Sb comp Yc X ι Φ Ψ u f c = 0 := by
  unfold uncutTerm
  rw [A.stayK_of_not hX, A.stayK_of_not hX]
  show Ad _ (0 : Mat) - (0 : Mat) = 0
  simp only [Ad, mul_zero, zero_mul, sub_zero]

section Terms

variable {b : A.outerI Sb → ℝ} (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
    (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb))
  {Y : Finset A.cubes.Idx} {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N}
  {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε η : ℝ}

include hb

theorem stay_isWalkFamily (X : κc) : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
    (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.stayK Sb comp Yc X) := (hb.restr_right_of _).restr_left _

/-- **`eq:uncut-pair`**: the term is at most `3η + ε` times the bound of the terms of `S`. -/
theorem norm_uncutTerm_le (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) (X : κc)
    {ι : A.outerI Sb} (hι : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    ‖A.uncutTerm Sb comp Yc X ι Φ (Ψ ι) (u ι) f c‖ ≤ (3 * η + ε) * termSize (A.outerω Sb) b (F.δI / 2 / 2) f ι c := by
  have h0 : 0 ≤ termSize (A.outerω Sb) b (F.δI / 2 / 2) f ι c := termSize_nonneg hb.b_nonneg ι c
  by_cases hX : (A.outerω Sb ι).X ⊆ Yc X
  · have hst := A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb X
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A.stayK Sb comp Yc X ι (Ψ ι) f c) _).trans
      (add_le_add (hst.norm_conj_sub_le A.hRM ι (h ι X hι hX).1 hη0 hη1 (h ι X hι hX).2.2 f c) (hst.norm_walkMove_sub_le A.hRM hcx ι (h ι X hι hX).2.1 f c))
  · rw [A.uncutTerm_of_not hX, norm_zero]
    positivity

/-- **The locality of a term**: it reads the quadruples and the matrices on the set of the walk, and `f` there. -/
theorem uncutTerm_congr (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ) (X : κc) {ι : A.outerI Sb} (hι : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y) {Φ' Ψ₁ Ψ₂ : Quad (TT) N}
    {u₁ u₂ : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hΨ : (A.outerω Sb ι).X ⊆ Yc X → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Ψ₁)
    (hE : Φ.EqOn Φ' (A.uncutSet Sb Yc Y)) (hE' : (A.outerω Sb ι).X ⊆ Yc X → Ψ₁.EqOn Ψ₂ (A.outerω Sb ι).X)
    (hu : (A.outerω Sb ι).X ⊆ Yc X → ∀ x ∈ (A.outerω Sb ι).X, u₁ x = u₂ x) {f f' : LBond (TT) → Mat}
    (hf : ∀ c, cm c ∈ A.uncutSet Sb Yc Y → f c = f' c) (c : LBond (TT)) :
    A.uncutTerm Sb comp Yc X ι Φ Ψ₁ u₁ f c = A.uncutTerm Sb comp Yc X ι Φ' Ψ₂ u₂ f' c := by
  by_cases hX : (A.outerω Sb ι).X ⊆ Yc X
  swap
  · rw [A.uncutTerm_of_not hX, A.uncutTerm_of_not hX]
  have hst := A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb X
  have hXY : (A.outerω Sb ι).X ⊆ A.uncutSet Sb Yc Y := A.subset_uncutSet hι hX
  have hread : ∀ (Θ : Quad (TT) N), Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Θ →
      ∀ g g' : LBond (TT) → Mat, (∀ c, cm c ∈ (A.outerω Sb ι).X → g c = g' c) → A.stayK Sb comp Yc X ι Θ g = A.stayK Sb comp Yc X ι Θ g' :=
    fun Θ hΘ g g' hg => by
      rw [hst.reads_last ι Θ hΘ g, hst.reads_last ι Θ hΘ g']
      refine congrArg _ (funext fun c' => ?_)
      show (if cm c' ∈ _ then g c' else 0) = if cm c' ∈ _ then g' c' else 0
      split_ifs with h
      · exact hg c' (enl4_sub_X _ (A.outerω Sb ι).last_mem h)
      · rfl
  have hΦX := hΦ.mono hXY
  unfold uncutTerm
  rw [← hst.local_quad ι _ _ (hE.mono hXY), ← hst.local_quad ι _ _ (hE' hX), hread Φ hΦX f f' fun c' h => hf c' (hXY h),
    hread Ψ₁ (hΨ hX) _ (fun c' => Ad (u₂ (cm c'))⁻¹ (f' c')) fun c' h => by rw [hu hX _ h, hf c' (hXY h)]]
  by_cases hc : cm c ∈ (A.outerω Sb ι).X
  · rw [hu hX _ hc]
  · have h0 : ∀ g, A.stayK Sb comp Yc X ι Ψ₁ g c = 0 := fun g => norm_le_zero_iff.1 ((hst.norm_apply_le A.hRM ι (hΨ hX) g c).trans
      (by unfold termSize; rw [ite_eq_right fun h => hc (enl4_sub_X _ (A.outerω Sb ι).first_mem h)]))
    rw [h0]
    simp only [Ad, mul_zero, zero_mul]

/-- **The sizes of the terms with the domain `Y`**: half of the decay of the walk gives the factor `e^{45κ - κ d(Y)}`. -/
theorem termSize_dom_le {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * κ) ≤ F.δI * (S.L : ℝ) ^ S.mM) {ι : A.outerI Sb}
    (hι : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    termSize (A.outerω Sb) b (F.δI / 2 / 2) f ι c ≤
      Real.exp (45 * κ) * Real.exp (-(κ * A.cubes.linSize Y)) * termSize (A.outerω Sb) b (F.δI / 8) f ι c := by
  have hI := F.δI_pos
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h1 : ∀ y y', (κ * A.cubes.linSize Y - 45 * κ) / (F.δI / 8) ≤ (A.outerω Sb ι).dist y y' := fun y y' => by
    have h2 := (A.outerω Sb ι).exp_linSize_le (g := A.cubes) (ρ := S.L ^ n) (δ := F.δI / 4) A.last_region A.small_cubes hκ (by linarith only [hI]) (by
      rw [A.side_cubes]
      have := mul_le_mul_of_nonneg_right hκM ha.le
      show 2 ^ 14 * (3 * κ) * sp S.L S.k n ≤ _
      have h3 : 0 ≤ F.δI * (S.L : ℝ) ^ S.mM * sp S.L S.k n := by positivity
      linarith only [this, h3]) y y'
    rw [hι, ← Real.exp_add, Real.exp_le_exp] at h2
    rw [div_le_iff₀ (by linarith only [hI])]
    linarith only [h2]
  have h3 := termSize_le_of_long (θ := F.δI / 8) (θ' := F.δI / 8) hb.b_nonneg (by linarith only [hI]) (f := f) h1 c
  rw [show F.δI / 8 + F.δI / 8 = F.δI / 2 / 2 by ring, mul_div_cancel₀ _ (by linarith only [hI] : F.δI / 8 ≠ 0)] at h3
  refine h3.trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 2
  ring

/-- The terms with the domain `Y` are summable, and their sum at a bond has the bound of a potential. -/
theorem uncut_hasSum (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) (X : κc)
    (f : LBond (TT) → Mat) (c : LBond (TT)) : Summable fun ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y} =>
      A.uncutTerm Sb comp Yc X ι.1 Φ (Ψ ι.1) (u ι.1) f c :=
  Summable.of_norm_bounded (((hb.summable_termSize A.hsep (θ := F.δI / 2 / 2) (by linarith only [F.δI_pos]) f c).subtype
    fun ι => (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y).mul_left (3 * η + ε)) fun ι => A.norm_uncutTerm_le hb hcx hε hη0 hη1 h X ι.2 f c

theorem norm_uncutData_le (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ)
    (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * κ) ≤ F.δI * (S.L : ℝ) ^ S.mM) {f : LBond (TT) → Mat} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) (c : LBond (TT)) :
    ‖A.uncutData Sb comp Yc Φ Ψ u f Y c‖ ≤ (3 * η + ε) * (countND F.RW * F.outerC (TT) CD) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) *
      Real.exp (45 * κ) * Real.exp (-(κ * A.cubes.linSize Y)) * t := by
  have hI := F.δI_pos
  set f' := restrBonds {c | cm c ∈ cubeSet A.cubes Y} f with hf'
  have hf't : ∀ c, ‖f' c‖ ≤ t := fun c => by
    rw [hf', restr_apply]
    split_ifs with hc
    exacts [ht c hc, by rw [norm_zero]; exact ht0]
  set E := Real.exp (45 * κ) * Real.exp (-(κ * A.cubes.linSize Y)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hεη : 0 ≤ 3 * η + ε := by positivity
  have hterm : ∀ ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y}, ‖A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f' c‖ ≤
      (3 * η + ε) * E * termSize (A.outerω Sb) b (F.δI / 8) f' ι.1 c := fun ι =>
    ((A.norm_uncutTerm_le hb hcx hε hη0 hη1 h (comp c) ι.2 f' c).trans
      (mul_le_mul_of_nonneg_left (A.termSize_dom_le hb hκ hκM ι.2 f' c) hεη)).trans (le_of_eq (mul_assoc _ _ _).symm)
  have h1 := hb.norm_tsum_subtype_le A.hRM A.hsep (θ := F.δI / 8) (ε := (3 * η + ε) * E) (t := t) (by linarith only [hI]) (A.r1_of (by linarith only [hI]))
    (mul_nonneg hεη hE0) (fun ι => (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y) (f := f') hf't
    (g := fun ι => A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f' c) c
    (A.uncut_hasSum (comp := comp) hb hcx hε hη0 hη1 h (comp c) f' c) hterm
  have h2 : A.uncutData Sb comp Yc Φ Ψ u f Y c =
      (-(1 / 2) : ℂ) • ∑' ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y}, A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f' c := by
    unfold uncutData
    refine congrArg (fun Z : Mat => (-(1 / 2) : ℂ) • Z) (tsum_congr fun ι => ?_)
    exact A.uncutTerm_congr hb (hΦ.mono A.uncutSet_subset) (comp c) ι.2 (Φ' := Φ) (Ψ₁ := Ψ ι.1) (Ψ₂ := Ψ ι.1) (u₁ := u ι.1) (u₂ := u ι.1) (fun hX => (h ι.1 _ ι.2 hX).1)
      (Quad.EqOn.refl _ _) (fun _ => Quad.EqOn.refl _ _) (fun _ _ _ => rfl) (fun c' hc' => by rw [hf', restr_apply]; exact (ite_eq_left (A.uncutSet_subset hc')).symm) c
  rw [h2, norm_smul, show ‖(-(1 / 2) : ℂ)‖ = 1 / 2 by norm_num]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (h1.trans (le_of_eq ?_))
  rw [hE]; ring

theorem uncutData_isPlaced (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (h : ∀ Y' ⊆ Y, A.IsUncut Sb Yc Y' Φ Ψ u ε η) (f : LBond (TT) → Mat) : IsPlaced (A.uncutData Sb comp Yc Φ Ψ u f) Y := fun Y' hY' c hc => by
  constructor
  · by_contra hY
    have : IsEmpty {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y'} := ⟨fun ι => hY (ι.2 ▸ (A.outerω Sb ι.1).isConn_dom)⟩
    refine hc ?_
    unfold uncutData
    rw [tsum_empty, smul_zero]
  · by_contra hcY
    refine hc ?_
    unfold uncutData
    refine (congrArg (fun Z : Mat => (-(1 / 2) : ℂ) • Z) ((tsum_congr fun ι => ?_).trans tsum_zero)).trans (smul_zero _)
    refine norm_le_zero_iff.1 ((A.norm_uncutTerm_le hb hcx hε hη0 hη1 (h Y' hY') (comp c) ι.2 f c).trans (le_of_eq ?_))
    unfold termSize
    rw [ite_eq_right fun h' => hcY (dom_X_subset ι (enl4_sub_X _ (A.outerω Sb ι.1).first_mem h')), mul_zero]

/-- **The bound of the potentials of the uncut walks** (Core, `lem:component-weight`(iv)): `3η + ε` is of the order of the number `α` of the pair. -/
theorem norm_uncutPot_le (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ)
    (h : ∀ Y' ⊆ Y, A.IsUncut Sb Yc Y' Φ Ψ u ε η) {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM) {f : LBond (TT) → Mat}
    (hfo : ∀ c ∉ A.outerSet Sb, f c = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) :
    ‖A.uncutPot Sb comp Yc Y Φ Ψ u f‖ ≤ 2 ^ 9 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * ((3 * η + ε) * (countND F.RW * F.outerC (TT) CD) *
      (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) * Real.exp (45 * (κ + 1)) * t) * t * Real.exp (-(κ * A.cubes.linSize Y)) := by
  have hB := majorant_nonneg hb
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 8) (by norm_num) (by linarith only [F.δI_pos])).le
  refine norm_linPair_le (by positivity) (A.card_bonds_le (Sb := bStarO S n \ Sb)) (A.uncutData_isPlaced hb hcx hε hη0 hη1 h f) hfo ht0 (by positivity) ht
    fun c => ?_
  exact (A.norm_uncutData_le (comp := comp) hb hcx hε hη0 hη1 hΦ (h Y subset_rfl) (κ := κ + 1) (by linarith only [hκ]) hκM ht0 ht c).trans (le_of_eq (by ring))

/-- The covariance of the data of the potentials. -/
theorem uncutData_gauge (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ) (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    (v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv : ∀ x, v x ∈ G.complexified)
    (hΦv : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) (Φ.gauge v))
    (v' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv' : ∀ ι x, v' ι x ∈ G.complexified)
    (h' : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X ((Ψ ι).gauge (v' ι))) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    A.uncutData Sb comp Yc (Φ.gauge v) (fun ι => (Ψ ι).gauge (v' ι)) (fun ι x => v x * u ι x * (v' ι x)⁻¹) (fun c => Ad (v (cm c)) (f c)) Y c =
      Ad (v (cm c)) (A.uncutData Sb comp Yc Φ Ψ u f Y c) := by
  let e : Mat ≃L[ℂ] Mat := ContinuousLinearEquiv.equivOfInverse (RelativeAverage.AdL (v (cm c))) (RelativeAverage.AdL (v (cm c))⁻¹)
    (fun X => Ad_inv_Ad _ X) fun X => Ad_Ad_inv' _ X
  unfold uncutData
  rw [Ad_smul]
  refine congrArg (fun Z : Mat => (-(1 / 2) : ℂ) • Z) (Eq.trans (tsum_congr fun ι => ?_) (e.map_tsum (f := fun ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y} =>
    A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f c)).symm)
  show _ = Ad (v (cm c)) _
  by_cases hX : (A.outerω Sb ι.1).X ⊆ Yc (comp c)
  swap
  · rw [A.uncutTerm_of_not hX, A.uncutTerm_of_not hX]
    simp only [Ad, mul_zero, zero_mul]
  have hst := A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)
  have h1 := congrFun (hst.covariant ι.1 Φ v hv (hΦ.mono (A.subset_uncutSet ι.2 hX)) (hΦv.mono (A.subset_uncutSet ι.2 hX)) f) c
  have h2 := congrFun (hst.covariant ι.1 (Ψ ι.1) (v' ι.1) (hv' ι.1) (h ι.1 _ ι.2 hX) (h' ι.1 _ ι.2 hX) fun c' => Ad (u ι.1 (cm c'))⁻¹ (f c')) c
  have h3 : (fun c' : LBond (TT) => Ad (v (cm c') * u ι.1 (cm c') * (v' ι.1 (cm c'))⁻¹)⁻¹ (Ad (v (cm c')) (f c'))) =
      fun c' => Ad (v' ι.1 (cm c')) (Ad (u ι.1 (cm c'))⁻¹ (f c')) := funext fun c' => by
    rw [← Ad_mul, ← Ad_mul]
    congr 1
    group
  unfold uncutTerm
  rw [h3, Ad_sub]
  refine congrArg₂ (· - ·) ((congrArg _ h2).trans ?_) h1
  show Ad _ (Ad (v' ι.1 (cm c)) _) = _
  rw [← Ad_mul, inv_mul_cancel_right, Ad_mul]

/-- **The locality of the potentials**: the pair and the outer field are read on the sets of the uncut walks, and the quadruple and the matrices of a walk only if the walk
stays, on the set of the walk. -/
theorem uncutPot_congr (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ) (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    {Φ' : Quad (TT) N} {Ψ' : A.outerI Sb → Quad (TT) N} {u' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (eΦ : Φ.EqOn Φ' (A.uncutSet Sb Yc Y))
    (eΨ : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → (Ψ ι).EqOn (Ψ' ι) (A.outerω Sb ι).X)
    (eu : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ x ∈ (A.outerω Sb ι).X, u ι x = u' ι x)
    {f f' : LBond (TT) → Mat} (ef : ∀ c, cm c ∈ A.uncutSet Sb Yc Y → f c = f' c) :
    A.uncutPot Sb comp Yc Y Φ Ψ u f = A.uncutPot Sb comp Yc Y Φ' Ψ' u' f' := by
  have hterm : ∀ c, A.uncutData Sb comp Yc Φ Ψ u f Y c = A.uncutData Sb comp Yc Φ' Ψ' u' f' Y c := fun c =>
    congrArg (fun q : Mat => (-(1 / 2) : ℂ) • q) (tsum_congr fun ι =>
      A.uncutTerm_congr hb hΦ (comp c) ι.2 (h ι.1 _ ι.2) eΦ (eΨ ι.1 _ ι.2) (eu ι.1 _ ι.2) ef c)
  refine congrArg (fun q : ℂ => -q) (Finset.sum_congr rfl fun c _ => ?_)
  rw [← hterm c]
  by_cases hc : cm c ∈ A.uncutSet Sb Yc Y
  · rw [ef c hc]
  · -- off the sets of the uncut walks the data vanish
    have h0 : A.uncutData Sb comp Yc Φ Ψ u f Y c = 0 := by
      have h1 : ∀ ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y}, A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f c = 0 := fun ι => by
        by_cases hX : (A.outerω Sb ι.1).X ⊆ Yc (comp c)
        swap
        · exact A.uncutTerm_of_not hX _ _ _ _ _
        have hst := A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)
        have hXY : (A.outerω Sb ι.1).X ⊆ A.uncutSet Sb Yc Y := A.subset_uncutSet ι.2 hX
        have h2 : ∀ Θ : Quad (TT) N, Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι.1).X Θ →
            ∀ g, A.stayK Sb comp Yc (comp c) ι.1 Θ g c = 0 := fun Θ hΘ g => norm_le_zero_iff.1 ((hst.norm_apply_le A.hRM ι.1 hΘ g c).trans
          (by unfold termSize; rw [ite_eq_right fun h => hc (hXY (enl4_sub_X _ (A.outerω Sb ι.1).first_mem h))]))
        unfold uncutTerm
        rw [h2 _ (h ι.1 _ ι.2 hX), h2 _ (hΦ.mono hXY)]
        simp only [Ad, mul_zero, zero_mul, sub_zero]
      unfold uncutData
      rw [tsum_congr h1, tsum_zero, smul_zero]
    rw [h0, mul_zero, mul_zero]

/-- **The invariance**: the pair is transformed by `v`, the quadruple `Ψ_ι` by `v_ι`, and the matrices `u_ι` by both. -/
theorem uncutPot_gauge (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ) (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    (v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv : ∀ x, v x ∈ G.complexified)
    (hΦv : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) (Φ.gauge v))
    (v' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv' : ∀ ι x, v' ι x ∈ G.complexified)
    (h' : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X ((Ψ ι).gauge (v' ι))) (f : LBond (TT) → Mat) :
    A.uncutPot Sb comp Yc Y (Φ.gauge v) (fun ι => (Ψ ι).gauge (v' ι)) (fun ι x => v x * u ι x * (v' ι x)⁻¹) (fun c => Ad (v (cm c)) (f c)) =
      A.uncutPot Sb comp Yc Y Φ Ψ u f :=
  linPair_gauge v (A.uncutData_gauge hb hΦ h v hv hΦv v' hv' h' f)

/-- **The invariance of the potentials, for data which are transforms on the sets of the walks only**: the quadruple `Φ'` is the transform of `Φ` by `v` on the sets
of the uncut walks, and for the walks which stay, `Ψ'_ι` is the transform of `Ψ_ι` by `v'_ι` and `u'_ι = v u_ι v'_ι⁻¹` on the set of the walk. -/
theorem uncutPot_eq_of_eqOn_gauge (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ) (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    (v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv : ∀ x, v x ∈ G.complexified)
    (hΦv : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) (Φ.gauge v))
    (v' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv' : ∀ ι x, v' ι x ∈ G.complexified)
    (h' : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X ((Ψ ι).gauge (v' ι)))
    {Φ' : Quad (TT) N} {Ψ' : A.outerI Sb → Quad (TT) N} {u' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (eΦ : (Φ.gauge v).EqOn Φ' (A.uncutSet Sb Yc Y))
    (eΨ : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ((Ψ ι).gauge (v' ι)).EqOn (Ψ' ι) (A.outerω Sb ι).X)
    (eu : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ x ∈ (A.outerω Sb ι).X, v x * u ι x * (v' ι x)⁻¹ = u' ι x)
    (f : LBond (TT) → Mat) :
    A.uncutPot Sb comp Yc Y Φ' Ψ' u' (fun c => Ad (v (cm c)) (f c)) = A.uncutPot Sb comp Yc Y Φ Ψ u f := by
  refine Eq.trans ?_ (A.uncutPot_gauge hb hΦ h v hv hΦv v' hv' h' f)
  refine congrArg (fun q : ℂ => -q) (Finset.sum_congr rfl fun c _ => congrArg (fun P : Mat => ntr (Ad (v (cm c)) (f c) * P)) ?_)
  refine congrArg (fun q : Mat => (-(1 / 2) : ℂ) • q) (tsum_congr fun ι => ?_)
  exact (A.uncutTerm_congr hb hΦv (comp c) ι.2 (h' ι.1 _ ι.2) eΦ (eΨ ι.1 _ ι.2) (eu ι.1 _ ι.2) (fun _ _ => rfl) c).symm

/-- The holomorphy of the data of the potentials. -/
theorem uncutData_analytic (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {Pr : Type*} [NormedAddCommGroup Pr]
    [NormedSpace ℂ Pr] {𝓛 : Set Pr} (h𝓛 : IsOpen 𝓛) {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)}
    {V : A.outerI Sb → Config N (SequenceAverages.N0 (TT))} {w' : A.outerI Sb → Pr → QuadCoord hG (S := TT)}
    {u : Pr → A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}
    (hw : ∀ l ∈ 𝓛, AnalyticAt ℂ w l) (hw' : ∀ ι, ∀ l ∈ 𝓛, AnalyticAt ℂ (w' ι) l) (hf : ∀ l ∈ 𝓛, AnalyticAt ℂ f l)
    (hu : ∀ ι x, ∀ l ∈ 𝓛, AnalyticAt ℂ (fun l => ((u l ι x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l ∧
      AnalyticAt ℂ (fun l => (((u l ι x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l)
    (hΦ : ∀ l ∈ 𝓛, A.AdmOn Y (pt hG U (w l))) (h : ∀ l ∈ 𝓛, A.IsUncut Sb Yc Y (pt hG U (w l)) (fun ι => pt hG (V ι) (w' ι l)) (u l) ε η) {l₀ : Pr}
    (hl₀ : l₀ ∈ 𝓛) (c : LBond (TT)) :
    AnalyticAt ℂ (fun l => A.uncutData Sb comp Yc (pt hG U (w l)) (fun ι => pt hG (V ι) (w' ι l)) (u l) (f l) Y c) l₀ := by
  -- a ball on which the outer field is bounded
  obtain ⟨R, hR, hball⟩ : ∃ R > 0, Metric.ball l₀ R ⊆ 𝓛 ∩ {l | ‖f l‖ < ‖f l₀‖ + 1} := by
    refine Metric.mem_nhds_iff.1 (Filter.inter_mem (h𝓛.mem_nhds hl₀) ?_)
    exact (hf l₀ hl₀).continuousAt.norm.eventually_lt continuousAt_const (by linarith only [])
  have hAd : ∀ {k : Pr → (Matrix (Fin N) (Fin N) ℂ)ˣ} {Z : Pr → Matrix (Fin N) (Fin N) ℂ} {l : Pr},
      AnalyticAt ℂ (fun l => ((k l : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l →
      AnalyticAt ℂ (fun l => (((k l)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l → AnalyticAt ℂ Z l →
      AnalyticAt ℂ (fun l => Ad (k l) (Z l)) l := fun h1 h2 h3 => (h1.fun_mul h3).fun_mul h2
  refine AnalyticAt.fun_const_smul (CoreLean.AnalyticSeries.analyticAt_tsum (f := fun (ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y}) l =>
    A.uncutTerm Sb comp Yc (comp c) ι.1 (pt hG U (w l)) (pt hG (V ι.1) (w' ι.1 l)) (u l ι.1) (f l) c)
    (M := fun ι => (3 * η + ε) * ((‖f l₀‖ + 1) * termSize (A.outerω Sb) b (F.δI / 2 / 2) (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) ι.1 c)) hR
    (fun ι l hl => ?_) (fun ι l hl => ?_) ?_)
  · have hl' := (hball hl).1
    by_cases hX : (A.outerω Sb ι.1).X ⊆ Yc (comp c)
    swap
    · refine (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr (Filter.Eventually.of_forall fun l => ?_)
      exact (A.uncutTerm_of_not hX _ _ _ _ _).symm
    have hst := A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)
    have h1 : AnalyticAt ℂ (fun l => fun c' : LBond (TT) => Ad (u l ι.1 (cm c'))⁻¹ (f l c')) l := analyticAt_pi_iff.2 fun c' =>
      hAd (k := fun l => (u l ι.1 (cm c'))⁻¹) (hu ι.1 _ l hl').2 (by simpa only [inv_inv] using (hu ι.1 _ l hl').1) (analyticAt_pi_iff.1 (hf l hl') c')
    exact (hAd (hu ι.1 _ l hl').1 (hu ι.1 _ l hl').2 (hst.term_analyticAt ι.1 (hw' ι.1 l hl') h1
      ((h𝓛.eventually_mem hl').mono fun l hl => (h l hl ι.1 _ ι.2 hX).1) c)).fun_sub
      (hst.term_analyticAt ι.1 (hw l hl') (hf l hl') ((h𝓛.eventually_mem hl').mono fun l hl => (hΦ l hl).mono (dom_X_subset ι)) c)
  · refine (A.norm_uncutTerm_le (Ψ := fun ι => pt hG (V ι) (w' ι l)) hb hcx hε hη0 hη1 (h l (hball hl).1) (comp c) ι.2 (f l) c).trans
      (mul_le_mul_of_nonneg_left (termSize_mono hb.b_nonneg (fun c' => ?_) ι.1 c) (by positivity))
    rw [norm_one, mul_one]
    exact (norm_le_pi_norm (f l) c').trans (hball hl).2.le
  · exact (((hb.summable_termSize A.hsep (θ := F.δI / 2 / 2) (by linarith only [F.δI_pos]) _ c).subtype
      fun ι => (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y).mul_left _).mul_left _

/-- **The holomorphy** along families of pairs, of quadruples `Ψ_ι`, of matrices `u_ι`, and of outer fields on an open set. -/
theorem uncutPot_analytic (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {Pr : Type*} [NormedAddCommGroup Pr]
    [NormedSpace ℂ Pr] {𝓛 : Set Pr} (h𝓛 : IsOpen 𝓛) {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)}
    {V : A.outerI Sb → Config N (SequenceAverages.N0 (TT))} {w' : A.outerI Sb → Pr → QuadCoord hG (S := TT)}
    {u : Pr → A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}
    (hw : ∀ l ∈ 𝓛, AnalyticAt ℂ w l) (hw' : ∀ ι, ∀ l ∈ 𝓛, AnalyticAt ℂ (w' ι) l) (hf : ∀ l ∈ 𝓛, AnalyticAt ℂ f l)
    (hu : ∀ ι x, ∀ l ∈ 𝓛, AnalyticAt ℂ (fun l => ((u l ι x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l ∧
      AnalyticAt ℂ (fun l => (((u l ι x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l)
    (hΦ : ∀ l ∈ 𝓛, A.AdmOn Y (pt hG U (w l))) (h : ∀ l ∈ 𝓛, A.IsUncut Sb Yc Y (pt hG U (w l)) (fun ι => pt hG (V ι) (w' ι l)) (u l) ε η) {l₀ : Pr}
    (hl₀ : l₀ ∈ 𝓛) : AnalyticAt ℂ (fun l => A.uncutPot Sb comp Yc Y (pt hG U (w l)) (fun ι => pt hG (V ι) (w' ι l)) (u l) (f l)) l₀ := by
  refine linPair_analyticAt (P := fun l => A.uncutData Sb comp Yc (pt hG U (w l)) (fun ι => pt hG (V ι) (w' ι l)) (u l) (f l))
    (fun c => (analyticAt_pi_iff.1 (hf l₀ hl₀)) c) (A.uncutData_analytic hb hcx hε hη0 hη1 h𝓛 hw hw' hf hu hΦ h hl₀)

end Terms

/-- **The sum of the potentials at the background**, where the matrices are the identity: `½(Σ_𝒳⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩ - ⟨A, Σ_ι s_ι S_ι A⟩)`. -/
theorem sum_uncutPot {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N} {ε : ℝ} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    (h : A.Bg Sb Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hΨ : A.IsStayMove Sb Yc Φ Ψ ε)
    (f : LBond (TT) → Mat) : ∑ Y, A.uncutPot Sb comp Yc Y Φ Ψ (fun _ _ => 1) f =
      1 / 2 * A.weightForm Sb comp Yc Ψ f - 1 / 2 * ∑ c, ntr (f c * (∑' ι, A.stayK Sb comp Yc (comp c) ι Φ f) c) := by
  have hI := F.δI_pos
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hfin : ∀ (X : κc) c, Summable fun ι => A.stayK Sb comp Yc X ι Φ f c := fun X c =>
    Summable.of_norm_bounded (hb.summable_termSize A.hsep (by linarith only [hI]) f c)
      fun ι => (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb X).norm_apply_le A.hRM ι (h.good.1.mono (Set.subset_univ _)) f c
  have hstay : ∀ (X : κc) c, (∑' ι, A.stayK Sb comp Yc X ι Φ f) c = ∑' ι, A.stayK Sb comp Yc X ι Φ f c := fun X c =>
    ((Pi.hasSum.1 (Pi.summable.2 (hfin X)).hasSum c).tsum_eq).symm
  have hd : ∀ c, Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.stayK Sb comp Yc (comp c) ι Φ f c := fun c =>
    Summable.of_norm_bounded ((hb.summable_termSize A.hsep (by linarith only [hI]) f c).mul_left ε) fun ι => A.norm_stayK_sub_le hb hcx hε hΨ (comp c) ι f c
  have h1 : ∀ c, ∑ Y, A.uncutData Sb comp Yc Φ Ψ (fun _ _ => 1) f Y c =
      (-(1 / 2) : ℂ) • ((∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c) - ∑' ι, A.stayK Sb comp Yc (comp c) ι Φ f c) := fun c => by
    have h2 : Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c := ((hd c).add (hfin (comp c) c)).congr fun ι => sub_add_cancel _ _
    have h3 : ∀ ι, A.uncutTerm Sb comp Yc (comp c) ι Φ (Ψ ι) (fun _ => 1) f c =
        A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.stayK Sb comp Yc (comp c) ι Φ f c := fun ι => by
      unfold uncutTerm
      simp only [Ad, inv_one, Units.val_one, one_mul, mul_one]
    rw [← h2.tsum_sub (hfin (comp c) c), ← (hasSum_fintype _).unique ((hd c).hasSum.tsum_fiberwise fun ι => (A.outerω Sb ι).dom A.cubes (S.L ^ n)), smul_sum]
    exact sum_congr rfl fun Y _ => congrArg (fun Z : Mat => (-(1 / 2) : ℂ) • Z) (tsum_congr fun ι => h3 ι.1)
  unfold uncutPot weightForm
  rw [sum_linPair, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.sum_apply, h1, hstay, mul_smul_comm, ntr_smul, mul_sub, ntr_sub]
  ring

/-- **The remainder is the sum of the local terms** (Core, `lem:component-weight`(iv), at the background):
`½Σ_𝒳⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩ - ½⟨A, SA⟩ = Σ_Y (𝐍^c(Y) + 𝐍^u(Y))`. -/
theorem remainder_eq_sum {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N} {ε : ℝ} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε)
    (hΨ : A.IsStayMove Sb Yc Φ Ψ ε) {f a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) (hfo : restrBonds (A.outerSet Sb) f = f)
    (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    1 / 2 * A.weightForm Sb comp Yc Ψ f - 1 / 2 * ∑ c, ntr (f c * (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) c) =
      ∑ Y, (A.cutPot Sb comp Yc Y Φ f + A.uncutPot Sb comp Yc Y Φ Ψ (fun _ _ => 1) f) := by
  rw [sum_add_distrib, A.sum_cutPot comp Yc h h' hγr hSb hf hfo ha, A.sum_uncutPot h hγr hSb hcx hε hΨ]
  ring

end ActStep

end CoreLean.WalkFamilies

end
