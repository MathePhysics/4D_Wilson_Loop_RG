module

public import CoreLean.WilsonLoop.Core.AssignedTermEstimate
public import CoreLean.WilsonLoop.Core.AssignedTermKept
public import CoreLean.WilsonLoop.Core.AssignedTermOld
public import CoreLean.WilsonLoop.Core.OpenArgs

/-!
# The functions left behind on domains without components

Core, `cor:assigned-terms`, `def:left-behind`, `prop:r-local-terms`.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label

namespace BoundaryFamily

variable {N m j : ℕ} [NeZero m] {π : CubeGrid m} {P ι : Type*}

/-- A function on the arguments of the common domain of the shares on each `Y`. -/
abbrev AssignedValue (B : BoundaryFamily N π j P) :=
  (Y : Finset π.Idx) → PairOn N (B.support Y) → ScaleForms N m → P →
    (Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) → (Fin j → Form1 N m) → ℂ

/-- The functions `𝖥°(Y)` of `cor:assigned-terms`, on the common domains of their summands.
The coefficients are independent of all fields and of the pair. -/
def assignedFamily (B : BoundaryFamily N π j P) (I : Finset ι)
    (w : ι → Finset π.Idx → ℝ) (v : ι → B.AssignedValue) : BoundaryFamily N π j P :=
  { B with toFun := fun Y q F p g h ↦ ∑ i ∈ I, (w i Y : ℂ) * v i Y q F p g h }


variable {G : GaugeGroup N} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)}
  {𝔘 : (Y : Finset π.Idx) → Set (PairOn N (B.support Y))} {Ω : ℕ → Finset (Site m)}
  {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site m)}
  {adm : Finset π.Idx → Set (Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
  {I : Finset ι} (w : ι → Finset π.Idx → ℝ) {v : ι → B.AssignedValue}

/-- Closure under assignment on common domains. Only the summands with a share on
`Y` need the boundary properties there. The reference family gives the domain
properties also when there are no summands. -/
theorem IsBoundaryShape.assignedFamily (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm)
    (hv : ∀ i ∈ I, ({ B with toFun := v i } : BoundaryFamily N π j P).IsBoundaryShape G
      {Y ∈ 𝒟 | w i Y ≠ 0} 𝔘 Ω ρ geo S adm) :
    (B.assignedFamily I w v).IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm where
  width_eq := hB.width_eq
  range_le := hB.range_le
  radii_valid := hB.radii_valid
  support_eq := hB.support_eq
  domain_subset := hB.domain_subset
  domain_admissible := hB.domain_admissible
  gauge_mem := hB.gauge_mem
  holomorphicAlong Y hY F p := by
    refine HolomorphicAlongFamilies.sum I (f := fun i (t : BdArgs N m j (B.support Y)) ↦
      (w i Y : ℂ) * v i Y t.1 F p t.2.1 t.2.2) fun i hi ↦ ?_
    by_cases hw : w i Y = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
      exact holomorphicAlongFamilies_const _
    exact (holomorphicAlongFamilies_const (w i Y : ℂ)).mul
      ((hv i hi).holomorphicAlong Y ⟨hY, hw⟩ F p)
  gauge_invariant Y hY F p t ht hr u hu hmem := by
    refine sum_congr rfl fun i hi ↦ ?_
    by_cases hw : w i Y = 0
    · simp [hw]
    exact congrArg ((w i Y : ℂ) * ·)
      ((hv i hi).gauge_invariant Y ⟨hY, hw⟩ F p t ht hr u hu hmem)
  rotation_local Y hY F p q h r r' he := by
    refine ⟨(hB.rotation_local Y hY F p q h r r' he).1, sum_congr rfl fun i hi ↦ ?_⟩
    by_cases hw : w i Y = 0
    · simp [hw]
    exact congrArg ((w i Y : ℂ) * ·)
      ((hv i hi).rotation_local Y ⟨hY, hw⟩ F p q h r r' he).2
  boundary_local Y hY F p q r h h' he := by
    refine ⟨(hB.boundary_local Y hY F p q r h h' he).1, sum_congr rfl fun i hi ↦ ?_⟩
    by_cases hw : w i Y = 0
    · simp [hw]
    exact congrArg ((w i Y : ℂ) * ·)
      ((hv i hi).boundary_local Y ⟨hY, hw⟩ F p q r h h' he).2
  boundary_reach Y hY F p q r h h' hm hm' he := by
    refine sum_congr rfl fun i hi ↦ ?_
    by_cases hw : w i Y = 0
    · simp [hw]
    exact congrArg ((w i Y : ℂ) * ·)
      ((hv i hi).boundary_reach Y ⟨hY, hw⟩ F p q r h h' hm hm' he)
  scale_local Y hY F F' he p := by
    refine ⟨(hB.scale_local Y hY F F' he p).1, fun q r h ↦ sum_congr rfl fun i hi ↦ ?_⟩
    by_cases hw : w i Y = 0
    · simp [hw]
    exact congrArg ((w i Y : ℂ) * ·) (((hv i hi).scale_local Y ⟨hY, hw⟩ F F' he p).2 q r h)

theorem isRealOnReal_assignedFamily
    (hv : ∀ i ∈ I, ∀ Y, w i Y ≠ 0 →
      ({ B with toFun := v i } : BoundaryFamily N π j P).IsRealAt G Y) :
    (B.assignedFamily I w v).IsRealOnReal G := by
  intro Y F p t ht hr
  simp only [assignedFamily, Complex.im_sum, Complex.im_ofReal_mul]
  refine sum_eq_zero fun i hi ↦ ?_
  by_cases hw : w i Y = 0
  · rw [hw, zero_mul]
  exact mul_eq_zero_of_right _ (hv i hi Y hw F p t ht hr)

theorem ReadsOn.assignedFamily {W : Finset (Site m)} (hB : B.ReadsOn 𝒟 W)
    (hv : ∀ i ∈ I, ({ B with toFun := v i } : BoundaryFamily N π j P).ReadsOn
      {Y ∈ 𝒟 | w i Y ≠ 0} W) :
    (B.assignedFamily I w v).ReadsOn 𝒟 W := by
  intro Y hY F p r h q q' he
  refine ⟨(hB Y hY F p r h q q' he).1, sum_congr rfl fun i hi ↦ ?_⟩
  by_cases hw : w i Y = 0
  · simp [hw]
  exact congrArg ((w i Y : ℂ) * ·) (hv i hi Y ⟨hY, hw⟩ F p r h q q' he).2

theorem readsRotatedFields_assignedFamily {anchors : Finset π.Idx → Finset (Site m)}
    (hv : ∀ i ∈ I, ({ B with toFun := v i } : BoundaryFamily N π j P).ReadsRotatedFields G
      {Y ∈ 𝒟 | w i Y ≠ 0} anchors) :
    (B.assignedFamily I w v).ReadsRotatedFields G 𝒟 anchors := by
  intro Y hY F p q r s h hs ht ht' hF ha
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hw : w i Y = 0
  · simp [hw]
  exact congrArg ((w i Y : ℂ) * ·) (hv i hi Y ⟨hY, hw⟩ F p q r s h hs ht ht' hF ha)

/-- Agreement of the functions on corresponding local arguments suffices for the
`rest` comparison in `OperationTerms.AgreeIn`. -/
theorem SameTermAt.assignedFamily {P' : Type*} {B' : BoundaryFamily N π j P'}
    {v' : ι → B'.AssignedValue} {Y : Finset π.Idx} {p : P} {p' : P'}
    (hB : B.SameTermAt B' Y Y p p')
    (hv : ∀ i ∈ I, w i Y ≠ 0 →
      ({ B with toFun := v i } : BoundaryFamily N π j P).SameTermAt
        { B' with toFun := v' i } Y Y p p') :
    (B.assignedFamily I w v).SameTermAt (B'.assignedFamily I w v') Y Y p p' := by
  obtain ⟨he, hd⟩ := hB
  refine ⟨he, fun F q r b ↦ ⟨(hd F q r b).1, fun hm ↦ sum_congr rfl fun i hi ↦ ?_⟩⟩
  by_cases hw : w i Y = 0
  · simp [hw]
  obtain ⟨_, hv'⟩ := hv i hi hw
  exact congrArg ((w i Y : ℂ) * ·) ((hv' F q r b).2 hm)

end BoundaryFamily

namespace StepFrame

open CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams) (ν : LumpedNumbers)
  {t : FormedTerm C G n} (r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4))
  {ρ : t.1.label.RChoice}

/-- The clauses on the assigned functions in `OperationTerms.IsLocal`. -/
structure AssignedRest (𝒯 : OperationTerms t (op n) ρ) (hn : n ≤ Φ.D₀.toSeqDom.k)
    (α κ' : ℝ) : Prop where
  rest_mem : ∀ x V, Φ.IsOperationPoint hL op ν t r ρ x V → ∀ Y ∈ restDomains ρ, let U := Φ.operationBackground hL t ρ x V
    (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig, 1, fun i : Fin n ↦ Φ.operationBoundaryFields hL t ρ U (i + 1)) ∈ 𝒯.rest.domain Y (t.1.fluct x) (operationPending t (op n) ρ x V)
  rest_isBounded : 𝒯.rest.IsBounded G (restDomains ρ) (fun Y ↦ Φ.Sp.layerPairsIn n (operationLabel hL t ρ).Ω (fun i ↦ Φ.c.fR * Φ.c.α₀ i) (fun i ↦ Φ.c.fR * Φ.c.α₁ i) (operationLabel hL t ρ).support (𝒯.rest.support Y))
    ((operationLabel hL t ρ).rotationLayers n t.1.label.ord_le) (Φ.radii (7 / 8)) (restGeometry ρ) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryBonds (fun Y ↦ Φ.rotationsNear n (restRegions ρ Y) (7 / 8)) α κ'
  rest_width : 𝒯.rest.width = 3
  rest_admissible : ∀ Y ∈ restDomains ρ, ∀ F p, ∀ q ∈ 𝒯.rest.domain Y F p, q.2.1 ∈ Φ.rotationsNear n (restRegions ρ Y) (7 / 8)
  rest_open : 𝒯.rest.HasOpenDomains G (restDomains ρ) ((operationLabel hL t ρ).rotationLayers n t.1.label.ord_le) (Φ.radii (7 / 8)) (restGeometry ρ) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryBonds
    fun Y ↦ Φ.rotationsNear n (restRegions ρ Y) (7 / 8)
  rest_real : 𝒯.rest.IsRealOnReal G
  rest_readsOn : 𝒯.rest.ReadsOn (restDomains ρ) (operationLabel hL t ρ).support
  rest_rotated : 𝒯.rest.ReadsRotatedFields G (restDomains ρ) fun Y ↦ (restRegions ρ Y).biUnion C.relicAnchors
  rest_defined : ∀ Y ∈ restDomains ρ, Φ.ContainsMovedPairs hn (operationLabel hL t ρ) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)) (restGeometry ρ) 𝒯.rest Y (restRegions ρ Y) (7 / 8)

section Collection

open Real

variable {ι β : Type*} {P : ROperationParams}

/-- The coefficients on the index set of old pieces, marked body pieces and
subtractions. This filter implements the separation from the lumped terms. -/
def assignedOutside (ρ : t.1.label.RChoice) (I : Finset ι)
    (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num) : Finset ι :=
  I.filter fun i ↦ ∀ X, ¬(u i).original (fun X : ρ.treated ↦ X.val) ⊆ assignedBodies ρ X

def assignedWeights (ρ : t.1.label.RChoice)
    (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num) :
    ι → Finset (C.pi n t.1.label.ord_le).Idx → ℝ :=
  fun i ↦ (u i).weight (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated) (C.R n)

/-- **The component `rest` of `OperationTerms`** on the common domains of the
readings. Its spare values outside the domains play no part in the estimate. -/
def assignedBoundary (ρ : t.1.label.RChoice)
    (D : BoundaryFamily N (C.pi n t.1.label.ord_le) n (OperationPending t P ρ))
    (I : Finset ι) (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num)
    (v : ι → D.AssignedValue) : BoundaryFamily N (C.pi n t.1.label.ord_le) n
      (OperationPending t P ρ) :=
  D.assignedFamily (assignedOutside ρ I u) (assignedWeights ρ u)
    fun i Y q F p g h ↦ (u i).signedValue (v i Y q F p g h)

omit [NeZero N] in
/-- The sum over the new domains, for a common argument restricted to the
individual supports. The agreement of the readings is needed only for a
nonzero share. -/
theorem sum_assignedBoundary
    (D : BoundaryFamily N (C.pi n t.1.label.ord_le) n (OperationPending t P ρ))
    (I : Finset ι) (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num)
    (v : ι → D.AssignedValue) (z : ι → ℂ) (q : ∀ Y, PairOn N (D.support Y))
    (F : ScaleForms N C.size) (p : OperationPending t P ρ)
    (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin n → Form1 N C.size)
    (hR : 180 ≤ C.R n)
    (hl : ∀ i ∈ assignedOutside ρ I u, z i ≠ 0 → AssignedAt ρ (u i) ∧
      (u i).CanLink (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated) (C.R n))
    (he : ∀ Y ∈ restDomains ρ, ∀ i ∈ assignedOutside ρ I u, assignedWeights ρ u i Y ≠ 0 →
      v i Y (q Y) F p g h = z i) :
    ∑ Y ∈ restDomains ρ, assignedBoundary ρ D I u v Y (q Y) F p g h =
      ∑ i ∈ assignedOutside ρ I u, (u i).signedValue (z i) := by
  refine Eq.trans ?_ (sum_assignedRest I u z hR
    (fun i hi hout ↦ hl i (mem_filter.2 ⟨hi, hout⟩)))
  refine sum_congr rfl fun Y hY ↦ sum_congr rfl fun i hi ↦ ?_
  change (assignedWeights ρ u i Y : ℂ) * (u i).signedValue (v i Y (q Y) F p g h) =
    (assignedWeights ρ u i Y : ℂ) * (u i).signedValue (z i)
  by_cases hw : assignedWeights ρ u i Y = 0
  · simp [hw]
  rw [he Y hY i hi hw]

omit [NeZero N] in
/-- **The boundary estimate of `OperationTerms.IsLocal.rest_isBounded`**.
The domain and covariance conditions are those of the common family and the
individual readings. The quantitative inputs are the old term bounds and counts
of `prop:r-local-terms`(iii). The choice of a marked cube for counting may depend
on `Y`. -/
theorem assignedBoundary_isBounded
    (D : BoundaryFamily N (C.pi n t.1.label.ord_le) n (OperationPending t P ρ))
    (I : Finset ι) (K : Finset β) (u : ι × β → AssignedIndex (C.pi n t.1.label.ord_le).num)
    (v : ι × β → D.AssignedValue)
    {𝔘 : (Y : Finset (C.pi n t.1.label.ord_le).Idx) → Set (PairOn N (D.support Y))}
    {Ω : ℕ → Finset (Site C.size)} {rad : BoundaryRadii}
    {S : ℕ → Set (Fin 4 × Site C.size)}
    {adm : Finset (C.pi n t.1.label.ord_le).Idx →
      Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (hD : D.IsBoundaryShape G (restDomains ρ) 𝔘 Ω rad (restGeometry ρ) S adm)
    (hs : ∀ i ∈ assignedOutside ρ (I ×ˢ K) u,
      ({ D with toFun := fun Y q F p g h ↦ (u i).signedValue (v i Y q F p g h) } :
        BoundaryFamily N (C.pi n t.1.label.ord_le) n (OperationPending t P ρ)).IsBoundaryShape
          G {Y ∈ restDomains ρ | assignedWeights ρ u i Y ≠ 0} 𝔘 Ω rad (restGeometry ρ) S adm)
    (hR : 180 ≤ C.R n) {a k k₁ d H : ℝ} (hk : 0 ≤ k + 3) (ha : 0 ≤ a)
    (h₁ : 420 * (k + 3) + 2 * a ≤ k₁ - 1) (ha' : 3 * 2 ^ 9 * exp (-a) ≤ 1)
    (σ : β → ℕ → Finset (C.pi n t.1.label.ord_le).Idx) (q : ι × β → ℕ)
    (hinj : Set.InjOn (fun j ↦ (σ j 0, σ j 1, σ j 2)) ↑K)
    (hv : ∀ Y ∈ restDomains ρ, ∀ F p, ∀ z ∈ D.domain Y F p,
      let g := C.pi n t.1.label.ord_le
      let X := fun X : ρ.treated ↦ X.val
      let J := t.1.label.pieceSources ρ.treated
      ∃ (B : ι → Finset g.Idx) (M kT : ι → ℝ), (∀ i ∈ I, 0 ≤ M i) ∧
        (∀ i ∈ I, k + kappaC + 4 ≤ kT i) ∧
        (∑ i ∈ I with B i ⊆ Y, M i * exp (-(kappaC * g.linSize (B i))) ≤
          H * exp (2 * g.linSize Y)) ∧
        ∀ i ∈ I, ∀ j ∈ K, (∀ l, ¬(u (i, j)).original X ⊆ assignedBodies ρ l) →
          assignedWeights ρ u (i, j) Y ≠ 0 → v (i, j) Y z.1 F p z.2.1 z.2.2 ≠ 0 →
          (u (i, j)).CanLink X J (C.R n) ∧
          (u (i, j)).CountsAt g X J Y (B i) (σ j) (q (i, j)) ∧
          ((∀ l < 3, σ j l = ∅) → d ≤ g.linSize (B i)) ∧
          ‖v (i, j) Y z.1 F p z.2.1 z.2.2‖ ≤
            M i * exp (-(kT i) * g.linSize (B i)) * exp (-(k₁ - 1) * q (i, j))) :
    (assignedBoundary ρ D (I ×ˢ K) u v).IsBounded G (restDomains ρ) 𝔘 Ω rad
      (restGeometry ρ) S adm (H * (exp (-d) + exp (-a * (C.R n - 1 : ℕ))) * exp 1) k := by
  refine ⟨hD.assignedFamily (assignedWeights ρ u) hs, ?_⟩
  intro Y hY F p z hz
  obtain ⟨B, M, kT, hM, hT, he, h⟩ := hv Y hY F p z hz
  exact norm_assignedRest_le hY hR hk ha h₁ ha' I K u
    (fun i ↦ v i Y z.1 F p z.2.1 z.2.2) B σ q M kT hM hT hinj he h


/-- A domain on the support of the assigned function. For an individual piece
this is the inverse image of its domain under the restriction of the pair. -/
abbrev AssignedDomain (t : FormedTerm C G n) (P : ROperationParams) (ρ : t.1.label.RChoice) :=
  (Y : Finset (C.pi n t.1.label.ord_le).Idx) → ScaleForms N C.size → OperationPending t P ρ →
    Set (BdArgs N C.size n ((restGeometry ρ).support 3 (C.R n / 8 + 4) Y))

/-- The reference family with the support and range of `cor:assigned-terms`(ii).
Only its domains are used by the assignment. -/
def assignedTemplate (D : AssignedDomain t P ρ) :
    BoundaryFamily N (C.pi n t.1.label.ord_le) n (OperationPending t P ρ) where
  width := 3
  range := C.R n / 8 + 4
  support := (restGeometry ρ).support 3 (C.R n / 8 + 4)
  domain := D
  toFun := fun _ _ _ _ _ _ ↦ 0

variable (I : Finset ι) (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num)

/-- Only the readings with a share in `Y` restrict the common domain there. -/
def assignedActive (ρ : t.1.label.RChoice) (I : Finset ι)
    (u : ι → AssignedIndex (C.pi n t.1.label.ord_le).num)
    (Y : Finset (C.pi n t.1.label.ord_le).Idx) : Finset ι :=
  (assignedOutside ρ I u).filter fun i ↦ assignedWeights ρ u i Y ≠ 0

/-- Intersect the ambient admissible domain with the domains of the readings. -/
def assignedCommon (D : AssignedDomain t P ρ) (E : ι → AssignedDomain t P ρ) :
    AssignedDomain t P ρ :=
  fun Y F p ↦ D Y F p ∩ ⋂ i : assignedActive ρ I u Y, E i.val Y F p

variable {D : AssignedDomain t P ρ} {E : ι → AssignedDomain t P ρ}

omit [NeZero N] in
theorem mem_assignedCommon {Y : Finset (C.pi n t.1.label.ord_le).Idx}
    {F : ScaleForms N C.size} {p : OperationPending t P ρ}
    {z : BdArgs N C.size n ((assignedTemplate D).support Y)} :
    z ∈ assignedCommon I u D E Y F p ↔
      z ∈ D Y F p ∧ ∀ i ∈ assignedActive ρ I u Y, z ∈ E i Y F p := by
  constructor
  · exact fun h ↦ ⟨h.1, fun i hi ↦ Set.mem_iInter.1 h.2 ⟨i, hi⟩⟩
  · exact fun h ↦ ⟨h.1, Set.mem_iInter.2 fun i ↦ h.2 i.val i.property⟩

omit [NeZero N] in
/-- Relative openness is preserved by taking the common domain. -/
theorem assignedCommon_open {Ω : ℕ → Finset (Site C.size)} {rad : BoundaryRadii}
    {S : ℕ → Set (Fin 4 × Site C.size)}
    {adm : Finset (C.pi n t.1.label.ord_le).Idx →
      Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (hD : (assignedTemplate D).HasOpenDomains G (restDomains ρ) Ω rad (restGeometry ρ) S adm)
    (hE : ∀ i, (assignedTemplate (E i)).HasOpenDomains G
      {Y ∈ restDomains ρ | i ∈ assignedActive ρ I u Y} Ω rad (restGeometry ρ) S adm) :
    (assignedTemplate (assignedCommon I u D E)).HasOpenDomains G (restDomains ρ) Ω rad
      (restGeometry ρ) S adm := fun Y hY F p ↦
  (hD Y hY F p).inter (BdArgs.IsRelOpen.iInter fun i : assignedActive ρ I u Y ↦
    hE i.val Y ⟨hY, i.property⟩ F p)

/-- Moved pairs admitted by the readings with a share at `Y` are admitted by the
collection (`cor:left-behind-pairs`). -/
theorem assignedCommon_defined {hn : n ≤ Φ.D₀.toSeqDom.k}
    {Y : Finset (C.pi n t.1.label.ord_le).Idx}
    (hD : Φ.ContainsMovedPairs hn (operationLabel hL t ρ)
      (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)) (restGeometry ρ)
      (assignedTemplate D) Y (restRegions ρ Y) (7 / 8))
    (hE : ∀ i ∈ assignedActive ρ I u Y, Φ.ContainsMovedPairs hn (operationLabel hL t ρ)
      (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)) (restGeometry ρ)
      (assignedTemplate (E i)) Y (restRegions ρ Y) (7 / 8)) :
    Φ.ContainsMovedPairs hn (operationLabel hL t ρ)
      (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)) (restGeometry ρ)
      (assignedTemplate (assignedCommon I u D E)) Y (restRegions ρ Y) (7 / 8) := by
  intro fl hf hg p l hl A Ω hΩ a hj hr hm hreg q hU hJ s b hs ha hb
  exact (mem_assignedCommon I u).2
    ⟨hD fl hf hg p l hl A Ω hΩ a hj hr hm hreg q hU hJ s b hs ha hb,
      fun i hi ↦ hE i hi fl hf hg p l hl A Ω hΩ a hj hr hm hreg q hU hJ s b hs ha hb⟩

end Collection

end StepFrame

end CoreLean.WilsonLoop

end
