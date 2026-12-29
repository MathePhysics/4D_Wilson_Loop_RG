module

public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.RetainedLandauGaugeRegularity
public import CoreLean.RetainedInteriorStraddling

@[expose] public section

/-! Data and the variational problem on the retained lattice. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  ConcretePairing PairConcrete RetainedGauge RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- The configurations with the specified averages on the layer bonds. -/
def DataFibre (S : SeqDom) (G : GaugeGroup N) (V : LBond S → GLN) : Set Cfg[S] :=
  {U | LatticeKappa.IsGField G U ∧ layerData S U = V}

/-- Stationarity against real variations in the kernel of the actual sequence average. -/
def CriticalField (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (U : Cfg[S]) : Prop :=
  ∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) →
    Qseq S (fun _ => True) logUnit U A = 0 →
    pairForm1 (aC S) A (current (aC S) hG U) = 0

/-- Minimality in the given data fibre and regularity class. -/
def MinimalField (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (α : ℝ) (V : LBond S → GLN) (U : Cfg[S]) : Prop :=
  U ∈ DataFibre S G V ∧ RegularField S hG U α ∧
    ∀ U' ∈ DataFibre S G V, RegularField S hG U' α → (action U).re ≤ (action U').re

/-- The two endpoints of a layer bond read the fine transformation at their actual sites. -/
def gaugeLayerData (S : SeqDom) (V : LBond S → GLN) (u : Fine[S] → GLN)
    (c : LBond S) : GLN :=
  u (crd S 0 c.val.2.1) * V c * (u (crd S 0 (S.bend c.scale c.val.2.1 c.val.2.2)))⁻¹

/-- A data bond at a later level is read from its layer when present and
from the one-step average of the preceding layer at exterior bonds. -/
def dataAtLevel (S : SeqDom) (V : LBond S → GLN) : (j : ℕ) → Config N (nn (hS S) S.mT S.k j)
  | 0 => layerConfig S V 0
  | j + 1 => fun μ x => by
    classical
    exact if hc : IsLayerBond S (j + 1, levelPoint S (j + 1) x, μ) then V ⟨_, hc⟩
      else Mcfg (hS S) S.mT S.k (fun _ => True) logUnit j (layerConfig S V j) μ x

/-- The four corners of an oriented plaquette at any retained level. -/
def dataCorner (S : SeqDom) (j : ℕ) (μ ν : Fin 4) (x : Level[S,j]) (a b : Bool) :
    Level[S,j] :=
  x + (if a then unit _ μ else 0) + (if b then unit _ ν else 0)

/-- A plaquette of the data meets its domain and stays outside the next one. -/
def IsDataPlaquette (S : SeqDom) (j : ℕ) (μ ν : Fin 4) (x : Level[S,j]) : Prop :=
  j ≤ S.k ∧ μ ≠ ν ∧ (∃ a b, levelPoint S j (dataCorner S j μ ν x a b) ∈ S.Ω j) ∧
    ∀ a b, levelPoint S j (dataCorner S j μ ν x a b) ∉ S.Ω (j + 1)

/-- Regularity of the data includes the averages on the exterior edges of its plaquettes. -/
def RegularData (S : SeqDom) (V : LBond S → GLN) (ε : ℝ) : Prop :=
  ∀ j μ ν x, IsDataPlaquette S j μ ν x →
    hs ((plaq (dataAtLevel S V j) μ ν x : Mat) - 1) ≤ ε

omit [NeZero N] in
theorem gaugeLayerData_inv (S : SeqDom) (V : LBond S → GLN) (u : Fine[S] → GLN) :
    gaugeLayerData S (gaugeLayerData S V u) (fun x => (u x)⁻¹) = V := by
  funext c
  simp only [gaugeLayerData, inv_inv]
  group

omit [NeZero N] in
/-- The iterated average gives exactly the two endpoint factors of the data action. -/
theorem layerData_gauge (S : SeqDom) (U : Cfg[S]) (u : Fine[S] → GLN) :
    layerData S (U.gauge u) = gaugeLayerData S (layerData S U) u := by
  funext c
  let j := c.scale
  let y := c.val.2.1
  let μ := c.val.2.2
  have hj : j ≤ S.k := c.property.1
  have hy : y ∈ S.TL j := c.property.2.1
  have hEnd : levelPoint S j (crd S j y + unit _ μ) = S.bend j y μ := by
    rw [levelPoint_step S hj, levelPoint_crd S hj hy, SFBounds.bend_eq_step]
  have hz : S.bend j y μ ∈ S.TL j := S.bend_mem hy μ
  have hCoord : crd S j y + unit _ μ = crd S j (S.bend j y μ) := by
    have H := congrArg (crd S j) hEnd
    rwa [levelCoordinates S hj] at H
  have hA : averaged S (U.gauge u) j =
      (averaged S U j).gauge (u ∘ SFCov.ups (hS S) S.mT S.k j) :=
    SFCov.Mpow_gauge _ _ _ U u j hj
  change averaged S (U.gauge u) j μ (crd S j y) =
    u (crd S 0 y) * averaged S U j μ (crd S j y) * (u (crd S 0 (S.bend j y μ)))⁻¹
  rw [hA, Config.gauge, Function.comp_apply, Function.comp_apply, hCoord,
    ups_crd S hj hy, ups_crd S hj hz]

omit [NeZero N] in
/-- Acting on a field acts on its fibre by the endpoint transformation. -/
theorem DataFibre.gauge {S : SeqDom} {G : GaugeGroup N} {V : LBond S → GLN} {U : Cfg[S]}
    (h : U ∈ DataFibre S G V) {u : Fine[S] → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    U.gauge u ∈ DataFibre S G (gaugeLayerData S V u) := by
  refine ⟨fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (hu x) (h.1 μ x))
    (G.carrier.inv_mem (hu _)), ?_⟩
  rw [layerData_gauge, h.2]

/-- The gauge transformation is a bijection of the two regular data fibres. -/
theorem regularFibre_gauge_bijOn (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (V : LBond S → GLN) (α : ℝ)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    Set.BijOn (fun U : Cfg[S] => U.gauge u)
      (DataFibre S G V ∩ {U | RegularField S hG U α})
      (DataFibre S G (gaugeLayerData S V u) ∩ {U | RegularField S hG U α}) := by
  have hInv (x : Fine[S]) : (u x)⁻¹ ∈ G.carrier := G.carrier.inv_mem (hu x)
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact ⟨DataFibre.gauge hU.1 hu, (hU.2 : RegularField S hG U α).gauge hComplex u hu⟩
  · intro U _ W _ h
    have he := congrArg (fun F : Cfg[S] => F.gauge (fun x => (u x)⁻¹)) h
    simpa only [RelativeAverage.gauge_gauge_inv] using he
  · intro W hW
    let U := W.gauge (fun x => (u x)⁻¹)
    refine ⟨U, ⟨?_, (hW.2 : RegularField S hG W α).gauge hComplex _ hInv⟩, ?_⟩
    · simpa only [gaugeLayerData_inv] using
        (DataFibre.gauge (V := gaugeLayerData S V u) hW.1 hInv)
    · simpa only [U, inv_inv] using
        RelativeAverage.gauge_gauge_inv W (fun x => (u x)⁻¹)

omit [NeZero N] in
/-- The trace pairing of two variations is invariant under simultaneous conjugation. -/
theorem pairForm1_gauge (S : SeqDom) (u : Fine[S] → GLN) (A B : Forms[S]) :
    pairForm1 (aC S) (AdF1 u A) (AdF1 u B) = pairForm1 (aC S) A B := by
  rw [pairForm1_apply', pairForm1_apply']
  apply Finset.sum_congr rfl
  intro μ _
  simp only [wpair_apply, AdF1]
  apply Finset.sum_congr rfl
  intro x _
  rw [ntr_Ad_mul, Ad_inv_Ad]

omit [NeZero N] in
/-- Covariance of the critical predicate from the covariance of the actual rows
(`lem:problem-covariance`, `eq:current-covariance`), for every `G`-valued gauge transformation. -/
theorem CriticalField.gauge_of_rows {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {U : Cfg[S]} (h : CriticalField S hG U)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier)
    (hQ : ∀ (A : Forms[S]) (c : LBond S),
      Qseq S (fun _ => True) logUnit (U.gauge u) (AdF1 u A) c =
        Ad (SFCov.uC S u c) (Qseq S (fun _ => True) logUnit U A c)) :
    CriticalField S hG (U.gauge u) := by
  intro A hA hZero
  let B := AdF1 (fun x => (u x)⁻¹) A
  have hRound : AdF1 u B = A := by
    funext μ x
    change Ad (u x) (Ad (u x)⁻¹ (A μ x)) = A μ x
    simpa only [inv_inv] using Ad_inv_Ad (u x)⁻¹ (A μ x)
  have hB : ∀ μ x, B μ x ∈ G.lie :=
    fun μ x => GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu x)) (hA μ x)
  have hBZero : Qseq S (fun _ => True) logUnit U B = 0 := by
    funext c
    have he := hQ B c
    rw [hRound, hZero] at he
    have H := congrArg (Ad (SFCov.uC S u c)⁻¹) he.symm
    rw [Ad_inv_Ad, Pi.zero_apply] at H
    simpa [Ad] using H
  rw [current_gauge_of_mem_carrier (aC S) hG U hu, ← hRound, pairForm1_gauge S]
  exact h B hB hBZero

/-- Gauge transformations preserve minima in corresponding data fibres. -/
theorem MinimalField.gauge {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {α : ℝ}
    {U : Cfg[S]} {V : LBond S → GLN} (h : MinimalField S hG α V U)
    (hComplex : G.carrier ≤ G.complexified) (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    MinimalField S hG α (gaugeLayerData S V u) (U.gauge u) := by
  refine ⟨DataFibre.gauge h.1 hu, h.2.1.gauge hComplex u hu, ?_⟩
  intro W hW hWreg
  obtain ⟨W', hW', hEq⟩ := (regularFibre_gauge_bijOn S hG hComplex V α u hu).2.2
    (show W ∈ DataFibre S G (gaugeLayerData S V u) ∩ {F | RegularField S hG F α} from ⟨hW, hWreg⟩)
  rw [← hEq, action_gauge, action_gauge]
  exact h.2.2 W' hW'.1 hW'.2

end

end CoreLean.RetainedVariational
