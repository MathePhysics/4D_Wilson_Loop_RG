import CoreLean.WilsonLoop.Proof.IteratedAverage
import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The variational problem on a support

This file sets up the variational problem of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
on a support: the data, the fields with given averages, the constraint set, and the minimal and
critical fields.  It proves that a minimiser exists when the constraint set is nonempty and lies
in the domain on which the averages are continuous.  References `l.N` are to lines of that file.

## The definitions of the Core

* `def:average` (l.1036-1051): the average `M(U)(c) = e^{iβ_c(U)} U([c])` on the set `𝒪_c` of the
  fields whose loops `ℓ_c(x, Γ, Γ')` satisfy `‖U(ℓ) - 1‖ ≤ r_G`, and `M(U)(c) = U([c])` otherwise;
  `M^n` is the `n`-fold iterate.
* `def:regular-fields`(ii) (l.4620): *data* on the determining set are a gauge field `V` on the
  bonds of the layers; `𝔙(V)` is the set of the gauge fields `U` on `T^{(0)}` with
  `M^j(U)(c) = V(c)` for the bonds `c` of `Γ_j`, `j ∈ [k]₀`.
* `def:regular-data` (l.5415-5422): for a bond `c` of a plaquette of the data of `Γ_j` with no end
  in `Ω_j`, `V(c) := M(V)(c)`; the data is regular with the constant `ε₁` if
  `|V(∂p') - 1| ≤ ε₁` for every plaquette `p'` of the data.
* `def:minimal` (l.5425-5433): for `U ∈ 𝔘(ε₀) ∩ 𝔙(V)`, `U` is *critical* if
  `⟨δA, J(U)⟩ = 0` for every `1`-form `δA` with values in `𝔤` and `Q δA = 0`, with the operator
  `Q = Q(U)` of `def:operators`; it is *minimal* in `𝔘(ε₀) ∩ 𝔙(V)` if `A(U) ≤ A(U')` for every
  `U'` in this set.
* `def:support`(ii), (iii) (l.6996-6999): on a support `W` the data and `𝔙_W(V)` are formed with
  the bonds of the layers with both ends in `W`, the action is `A_W`, and the forms `δA` live on
  the bonds of `W`.
* `thm:minimiser`(i) (l.5600-5614, proof l.6883): for regular data with `ε₁ ≤ a^v_1` there is a
  `U ∈ 𝔘(B₃ε₁) ∩ 𝔙(V)` which is minimal in `𝔘(a^v_0) ∩ 𝔙(V)`; `thm:support` (l.7022) states it on
  a support.

## The model

* The lattice `T^{(j)}` has `Scales.cellNum j` points per side, and the data are a family
  `V : CoreLean.WilsonLoop.Data G S` of gauge fields on all of `T^{(j)}`, `j ≥ 0`; only their
  values on the bonds of the layers (and, for the regularity, on the bonds of `𝖡¹_c`) enter.
* The field on `W` is continued off `W` by the datum `V₀` of the layer `Γ₀`
  (`CoreLean.WilsonLoop.Data.background`).  For a support every bond off `W` is a bond of `Γ₀`
  (`def:support`, the proof of `lem:support`), on which a field of `𝔙(V)` equals `V₀`; so the
  continued field is the field on the torus which `lem:support` associates with the field on `W`,
  and `M^j` of the continued field is `M^j` of the Core.
* The average of order `j` is `CoreLean.WilsonLoop.averagePow`, which reads a field of the lattice
  with `fineSize L (cellNum j) j` sites per side; this is the fine lattice, and
  `CoreLean.WilsonLoop.GField.cast` transports the fields along the equality of the sizes.
* The operator `Q(U)` of `def:operators` (the relative averages of `def:relative-average`) is not
  formalised on the lattice of `CoreLean.WilsonLoop`: criticality is defined for a given family
  `Q` of maps from `1`-forms to any type with a zero, to be instantiated with the relative average.

## The domain of the averages and the closedness of the constraint set

The average is not continuous: it jumps where a loop leaves the ball of radius `r_G`.  The set
`𝔙(V)` is therefore not closed in general.  We use the closed set
`CoreLean.WilsonLoop.avgDomain` of the fine fields at which every average of the iteration takes
the first branch of `eq:average`, at every bond; on it `M^j` is continuous
(`CoreLean.WilsonLoop.isClosed_avgDomain`, `CoreLean.WilsonLoop.continuousOn_averagePow`), and
`𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪` is compact.  In the Core every estimate concerns fields in `𝒪`
(the remark after `def:average`, l.1053, and `lem:average-domain`); that `𝔘_W(α)` lies in `𝒪`
for small `α` is not proved here, and the existence theorem takes the inclusion as a hypothesis.
Note that `𝒪` asks the first branch at *every* bond of every scale, of the field continued by
`V₀`; the Core needs it only at the bonds which the constraints read.

## Main definitions

* `CoreLean.WilsonLoop.GField.cast`: a gauge field transported along an equality of sizes.
* `CoreLean.WilsonLoop.Config.AvgLoopsIn`, `CoreLean.WilsonLoop.avgDomain`: the set `𝒪` for one
  step and for `k` steps.
* `CoreLean.WilsonLoop.Data`, `CoreLean.WilsonLoop.Data.background`.
* `CoreLean.WilsonLoop.fieldAverage S hr j`: `M^j` from the fine lattice to `T^{(j)}`.
* `CoreLean.WilsonLoop.dataPlaqField`, `CoreLean.WilsonLoop.IsRegularData`: the data with the
  averages on the outer bonds of the plaquettes, and regular data on `W` (`def:regular-data`).
* `CoreLean.WilsonLoop.fieldsWithData`: `𝔙_W(V)`.
* `CoreLean.WilsonLoop.constraintSet`: `𝔘_W(α) ∩ 𝔙_W(V)`.
* `CoreLean.WilsonLoop.IsMinimal`, `CoreLean.WilsonLoop.IsCritical`: `def:minimal` on `W`.
* `CoreLean.WilsonLoop.MinimiserExists`: the statement of `thm:minimiser`(i) on `W`, as a `Prop`.

## Main results

* `CoreLean.WilsonLoop.isClosed_constraintSet_inter`,
  `CoreLean.WilsonLoop.isCompact_constraintSet_inter`: `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪` is compact.
* `CoreLean.WilsonLoop.exists_isMinOn_constraintSet_inter`: the action attains its minimum on it
  when it is nonempty.
* `CoreLean.WilsonLoop.exists_isMinimal_of_nonempty`: if `𝔘_W(α) ∩ 𝔙_W(V)` is nonempty and lies in
  `𝒪`, a minimal field exists.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Transport along an equality of sizes -/

namespace GField

variable {G : GaugeGroup N} {n n' : ℕ}

/-- A gauge field of the lattice with `n` sites per side as a gauge field of the lattice with
`n' = n` sites per side. -/
def cast (h : n = n') (V : GField G n) : GField G n' := h ▸ V

@[simp]
theorem cast_rfl (V : GField G n) : V.cast rfl = V := rfl

theorem continuous_cast (h : n = n') : Continuous (cast (G := G) h) := by
  subst h
  exact continuous_id

theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (V : GField G n) :
    (V.cast h).cast h' = V.cast (h.trans h') := by
  subst h h'
  rfl

end GField

/-! ### The domain of the average -/

section AvgDomain

open AverageHolo BlockPaths

variable {n : ℕ}

/-- The loops `ℓ_c(x, Γ, Γ')` of every bond `c` of the coarse lattice lie in the ball of radius
`r` about `1` in the operator norm: the configuration lies in `⋂_c 𝒪_c` (Core, `def:average`),
for the paths of `CoreLean.Config.blockAverage`. -/
def _root_.CoreLean.Config.AvgLoopsIn (r : ℝ) (L : ℕ) (U : Config N (L * n)) : Prop :=
  ∀ (μ : Fin 4) (y : Site n) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
    Average.InBall r (U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ'))

theorem isClosed_avgLoopsIn {G : GaugeGroup N} (r : ℝ) (L : ℕ) :
    IsClosed {V : GField G (L * n) | V.toConfig.AvgLoopsIn r L} := by
  simp only [Config.AvgLoopsIn, Set.ofPred_forall]
  refine isClosed_iInter fun μ ↦ isClosed_iInter fun y ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun Γ ↦ isClosed_iInter fun Γ' ↦ isClosed_le ?_ continuous_const
  exact ((Units.continuous_val.comp (continuous_subtype_val.comp
    (GField.continuous_hol (G := G) _))).sub continuous_const).norm

namespace Average

open CoreLean.Average

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- The average with the logarithm on the ball of radius `r < 1` depends continuously on
transports which depend continuously on a parameter, on the set of the parameters at which every
loop lies in the ball. -/
theorem continuousOn_avg_inBall {α : Type*} [TopologicalSpace α] {r : ℝ} (hr : r < 1)
    {g : α → ∀ x, P x → GLN} {h : α → ι → GLN} {g' : α → ∀ x, P' x → GLN} {k : α → GLN}
    (hg : ∀ x Γ, Continuous fun a ↦ g a x Γ) (hh : ∀ x, Continuous fun a ↦ h a x)
    (hg' : ∀ x Γ', Continuous fun a ↦ g' a x Γ') (hk : Continuous k) :
    ContinuousOn (fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a))
      {a | ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ')} := by
  set S : Set α := {a | ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ')}
  have hl : ∀ x Γ Γ', Continuous fun a ↦ ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat) :=
    fun x Γ Γ' ↦ Units.continuous_val.comp
      ((((hg x Γ).mul (hh x)).mul (hg' x Γ').inv).mul hk.inv)
  have hlog : ∀ x Γ Γ', ContinuousOn
      (fun a ↦ LogM ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) S :=
    fun x Γ Γ' ↦ (continuousOn_LogM hr).comp (hl x Γ Γ').continuousOn fun a ha ↦ ha x Γ Γ'
  have hβ : ContinuousOn (fun a ↦ beta logU (g a) (h a) (g' a) (k a)) S := by
    refine continuousOn_finsetSum _ fun x _ ↦ continuousOn_finsetSum _ fun Γ _ ↦
      continuousOn_finsetSum _ fun Γ' _ ↦ ?_
    exact ((hlog x Γ Γ').const_smul (1 / Complex.I : ℂ)).const_smul (wt P P' x)
  have hf : ContinuousOn (fun a ↦ expU (Complex.I • beta logU (g a) (h a) (g' a) (k a)) * k a)
      S :=
    (continuous_expU.comp_continuousOn (hβ.const_smul Complex.I)).mul hk.continuousOn
  refine hf.congr fun a ha ↦ ?_
  simp only [avg]
  split_ifs with h'
  · rfl
  · exact absurd ha h'

end Average

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)

/-- The average is continuous on the closed set `⋂_c 𝒪_c` (Core, `def:average`: "the second line
of `eq:average` … plays no role in any estimate"). -/
theorem continuousOn_blockAverage [NeZero (L * n)] :
    ContinuousOn (blockAverage G hr L : GField G (L * n) → GField G n)
      {V | V.toConfig.AvgLoopsIn r L} := by
  refine continuousOn_pi.2 fun μ ↦ continuousOn_pi.2 fun y ↦ ?_
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  have hc : ∀ γ : List (Bond (L * n)), Continuous fun V : GField G (L * n) ↦ V.toConfig.hol γ :=
    fun γ ↦ continuous_subtype_val.comp (GField.continuous_hol γ)
  refine (Average.continuousOn_avg_inBall hr.lt_one (fun _ _ ↦ hc _) (fun _ ↦ hc _)
    (fun _ _ ↦ hc _) (hc _)).mono fun V hV x Γ Γ' ↦ ?_
  rw [loop_eq_holZ]
  exact hV μ y x Γ Γ'

variable [NeZero L]

/-- The closed set `𝒪` of the fields of the lattice `k` steps finer at which every average of the
iteration `M^k` takes the first branch of `eq:average`, at every bond. -/
def avgDomain {n : ℕ} [NeZero n] : (k : ℕ) → Set (GField G (fineSize L n k))
  | 0 => Set.univ
  | k + 1 => {V | V.toConfig.AvgLoopsIn r L ∧ blockAverage G hr L V ∈ avgDomain k}

variable {n : ℕ} [NeZero n]

/-- `𝒪` is closed, and `M^k` is continuous on it. -/
theorem isClosed_avgDomain_and_continuousOn (k : ℕ) :
    IsClosed (avgDomain hr L (n := n) k) ∧
      ContinuousOn (averagePow G hr L (n := n) k) (avgDomain hr L k) := by
  induction k with
  | zero => exact ⟨isClosed_univ, continuous_id.continuousOn⟩
  | succ k ih =>
    have hA := isClosed_avgLoopsIn (G := G) (n := fineSize L n k) r L
    have hB := continuousOn_blockAverage hr L (n := fineSize L n k)
    have he : avgDomain hr L (n := n) (k + 1) =
        {V | V.toConfig.AvgLoopsIn r L} ∩ blockAverage G hr L ⁻¹' avgDomain hr L k := rfl
    refine ⟨he ▸ hB.preimage_isClosed_of_isClosed hA ih.1, ?_⟩
    rw [he]
    exact ih.2.comp (hB.mono Set.inter_subset_left) fun V hV ↦ hV.2

theorem isClosed_avgDomain (k : ℕ) : IsClosed (avgDomain hr L (n := n) k) :=
  (isClosed_avgDomain_and_continuousOn hr L k).1

theorem continuousOn_averagePow (k : ℕ) :
    ContinuousOn (averagePow G hr L (n := n) k) (avgDomain hr L k) :=
  (isClosed_avgDomain_and_continuousOn hr L k).2

end AvgDomain

/-! ### The averages from the fine lattice -/

namespace Scales

variable (S : Scales)

instance : NeZero S.L := ⟨S.L_pos.ne'⟩

/-- The lattice `j` steps finer than `T^{(j)}` is the fine lattice. -/
theorem fineSize_cellNum {j : ℕ} (hj : j ≤ S.mT + S.k) :
    S.size = fineSize S.L (S.cellNum j) j := by
  rw [fineSize_eq, S.L_pow_mul_cellNum hj]

end Scales

section FieldAverage

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- The average `M^j` of order `j` of a gauge field on the fine lattice, a gauge field on
`T^{(j)}` (Core, `def:average`). -/
def fieldAverage (j : ℕ) (hj : j ≤ S.k) (V : GField G S.size) : GField G (S.cellNum j) :=
  averagePow G hr S.L j (V.cast (S.fineSize_cellNum (by omega)))

/-- The fields of the fine lattice at which the averages of all orders `j ≤ k` take the first
branch of `eq:average` at every bond (the set `𝒪`). -/
def fineAvgDomain : Set (GField G S.size) :=
  {V | ∀ j (hj : j ≤ S.k), V.cast (S.fineSize_cellNum (by omega)) ∈ avgDomain hr S.L j}

theorem isClosed_fineAvgDomain : IsClosed (fineAvgDomain S hr) := by
  simp only [fineAvgDomain, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun hj ↦
    (isClosed_avgDomain hr S.L j).preimage (GField.continuous_cast _)

theorem continuousOn_fieldAverage (j : ℕ) (hj : j ≤ S.k) :
    ContinuousOn (fieldAverage S hr j hj) (fineAvgDomain S hr) :=
  (continuousOn_averagePow hr S.L j).comp (GField.continuous_cast _).continuousOn
    fun _ hV ↦ hV j hj

end FieldAverage

/-! ### Data -/

/-- Data for the scales `S`: a gauge field on every lattice `T^{(j)}` (Core,
`def:regular-fields`(ii)).  Only the values on the bonds of the layers enter `𝔙(V)`. -/
abbrev Data (G : GaugeGroup N) (S : Scales) := (j : ℕ) → GField G (S.cellNum j)

namespace Data

variable {G : GaugeGroup N} {S : Scales}

/-- The datum of the layer `Γ₀` as a gauge field on the fine lattice: the background by which a
field on a support is continued. -/
def background (V : Data G S) : GField G S.size := (V 0).cast S.cellNum_zero

end Data

section Problem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- The data on the plaquettes of the layer `Γ_j` (Core, `def:regular-data`): `V_j` on the bonds
with an end in `Ω_j`, and the average `M(V_{j-1})` on the others. -/
def dataPlaqField (V : Data G S) : (j : ℕ) → j ≤ S.k → GField G (S.cellNum j)
  | 0, _ => V 0
  | j + 1, hj => fun μ y ↦
    if (S.cells (j + 1) hj).centre y ∈ D.Ω (j + 1) ∨
        (S.cells (j + 1) hj).centre (y + unit _ μ) ∈ D.Ω (j + 1) then V (j + 1) μ y
    else blockAverage G hr S.L ((V j).cast (S.L_mul_cellNum_succ (by omega)).symm) μ y

/-- The data are regular on `W` with the constant `ε₁` (Core, `def:regular-data` and
`def:support`(ii)): `|V(∂p') - 1| ≤ ε₁` for the plaquettes `p'` of the data of every layer whose
corners lie in `W`, with the averages `M(V)` on the bonds of `p'` with no end in `Ω_j`.  For
`W = 𝕋` this is `def:regular-data`. -/
def IsRegularData (V : Data G S) (ε₁ : ℝ) : Prop :=
  ∀ j (hj : j ≤ S.k), ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
    (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ ε₁

/-- The set `𝔙_W(V)` of the fields on `W` with the data `V` (Core, `def:regular-fields`(ii),
`def:support`(ii)): `M^j(U)(c) = V(c)` for the bonds `c` of `Γ_j` with both ends in `W`, the field
`U` being continued off `W` by the datum `V₀`. -/
def fieldsWithData (V : Data G S) : Set (SupportField G W) :=
  {U | ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
    (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
      fieldAverage S hr j hj (U.extend V.background) b.1 b.2 = V j b.1 b.2}

/-- The fields on `W` whose continuation by `V₀` lies in the domain `𝒪` of the averages. -/
def avgDomainOn (V : Data G S) : Set (SupportField G W) :=
  {U | U.extend V.background ∈ fineAvgDomain S hr}

/-- The constraint set `𝔘_W(α) ∩ 𝔙_W(V)` of the variational problem on `W` (Core,
`def:minimal`, `def:support`). -/
def constraintSet (hG : G.LieInput) (α : ℝ) (V : Data G S) : Set (SupportField G W) :=
  regularFields D W hG α ∩ fieldsWithData hr D W V

/-- A field is *minimal* in `𝔘_W(ε₀) ∩ 𝔙_W(V)` if it lies in this set and has the least action
`A_W` on it (Core, `def:minimal`(ii), `def:support`(iii)). -/
def IsMinimal (hG : G.LieInput) (ε₀ : ℝ) (V : Data G S) (U : SupportField G W) : Prop :=
  U ∈ constraintSet hr D W hG ε₀ V ∧
    IsMinOn SupportField.action (constraintSet hr D W hG ε₀ V) U

/-- A field is *critical* (Core, `def:minimal`(i), `def:support`(iii)): it lies in
`𝔘_W(ε₀) ∩ 𝔙_W(V)`, and `⟨δA, J(U)⟩ = 0` for every `1`-form `δA` on the bonds of `W` with values
in `𝔤` and `Q(U) δA = 0`.  The operator `Q(U)` of `def:operators` is the argument `Q`; the pairing
`eq:pairing` and the current are those of the fine lattice, of the field continued by `V₀`. -/
def IsCritical (hG : G.LieInput) (ε₀ : ℝ) (V : Data G S) {β : Type*} [Zero β]
    (Q : SupportField G W → Form1 N S.size → β) (U : SupportField G W) : Prop :=
  U ∈ constraintSet hr D W hG ε₀ V ∧
    ∀ δA : Form1 N S.size, (∀ μ x, δA μ x ∈ G.lie) → (∀ μ x, (μ, x) ∉ bondsIn W → δA μ x = 0) →
      Q U δA = 0 →
        pair1 (S.spacing 0 : ℂ) δA
          (current (S.spacing 0 : ℂ) hG (U.extend V.background).toConfig) = 0

/-- The statement of `thm:minimiser`(i) on `W` (Core, `thm:support`), for given numbers
`a^v_0`, `a^v_1`, `B₃`: for data which are regular on `W` with a constant `ε₁ ≤ a^v_1` there is a
field in `𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` which is minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`.  It is not proved
here. -/
def MinimiserExists (hG : G.LieInput) (a₀v a₁v B₃ : ℝ) : Prop :=
  ∀ (V : Data G S) (ε₁ : ℝ), ε₁ ≤ a₁v → IsRegularData hr D W V ε₁ →
    ∃ U ∈ regularFields D W hG (B₃ * ε₁), IsMinimal hr D W hG a₀v V U

variable {hr D W}

/-! ### Closedness and existence -/

omit [CompactSpace G.carrier] in
private theorem isClosed_inter_iInter {X : Type*} {ι : Sort*} [TopologicalSpace X] {A : Set X}
    {T : ι → Set X} (hA : IsClosed A) (h : ∀ i, IsClosed (A ∩ T i)) :
    IsClosed (A ∩ ⋂ i, T i) := by
  have e : A ∩ ⋂ i, T i = A ∩ ⋂ i, (A ∩ T i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨h.1, fun i ↦ ⟨h.1, h.2 i⟩⟩, fun h ↦ ⟨h.1, fun i ↦ (h.2 i).2⟩⟩
  rw [e]
  exact hA.inter (isClosed_iInter h)

theorem isClosed_avgDomainOn (V : Data G S) : IsClosed (avgDomainOn hr W V) :=
  (isClosed_fineAvgDomain S hr).preimage (SupportField.continuous_extend _)

/-- `𝔙_W(V) ∩ 𝒪` is closed. -/
theorem isClosed_avgDomainOn_inter_fieldsWithData (V : Data G S) :
    IsClosed (avgDomainOn hr W V ∩ fieldsWithData hr D W V) := by
  have hA := isClosed_avgDomainOn (hr := hr) (W := W) V
  simp only [fieldsWithData, Set.ofPred_forall]
  refine isClosed_inter_iInter hA fun j ↦ isClosed_inter_iInter hA fun hj ↦
    isClosed_inter_iInter hA fun b ↦ isClosed_inter_iInter hA fun _ ↦
    isClosed_inter_iInter hA fun _ ↦ isClosed_inter_iInter hA fun _ ↦ ?_
  have hc : ContinuousOn (fun U : SupportField G W ↦
      fieldAverage S hr j hj (U.extend V.background) b.1 b.2) (avgDomainOn hr W V) := by
    have h : ContinuousOn (fun U : SupportField G W ↦
        fieldAverage S hr j hj (U.extend V.background)) (avgDomainOn hr W V) :=
      (continuousOn_fieldAverage S hr j hj).comp
        (SupportField.continuous_extend V.background).continuousOn fun _ hU ↦ hU
    exact (continuous_apply b.2).comp_continuousOn ((continuous_apply b.1).comp_continuousOn h)
  exact hc.preimage_isClosed_of_isClosed hA (isClosed_singleton (x := V j b.1 b.2))

/-- `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪` is closed. -/
theorem isClosed_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S) :
    IsClosed (constraintSet hr D W hG α V ∩ avgDomainOn hr W V) := by
  rw [constraintSet, Set.inter_assoc, Set.inter_comm (fieldsWithData _ _ _ _)]
  exact (isClosed_regularFields D W hG α).inter (isClosed_avgDomainOn_inter_fieldsWithData V)

/-- `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪` is compact. -/
theorem isCompact_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S) :
    IsCompact (constraintSet hr D W hG α V ∩ avgDomainOn hr W V) :=
  (isClosed_constraintSet_inter hG α V).isCompact

/-- The action attains its minimum on `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪` when this set is nonempty. -/
theorem exists_isMinOn_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hne : (constraintSet hr D W hG α V ∩ avgDomainOn hr W V).Nonempty) :
    ∃ U ∈ constraintSet hr D W hG α V ∩ avgDomainOn hr W V,
      IsMinOn SupportField.action (constraintSet hr D W hG α V ∩ avgDomainOn hr W V) U :=
  (isCompact_constraintSet_inter hG α V).exists_isMinOn hne
    SupportField.continuous_action.continuousOn

/-- A minimal field exists (Core, `def:minimal`(ii)) when the constraint set `𝔘_W(α) ∩ 𝔙_W(V)`
is nonempty and lies in the domain `𝒪` of the averages.  The nonemptiness for regular data is
`thm:minimiser`(i) (`CoreLean.WilsonLoop.MinimiserExists`). -/
theorem exists_isMinimal_of_nonempty (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hsub : constraintSet hr D W hG α V ⊆ avgDomainOn hr W V)
    (hne : (constraintSet hr D W hG α V).Nonempty) :
    ∃ U, IsMinimal hr D W hG α V U := by
  rw [← Set.inter_eq_left.2 hsub] at hne
  obtain ⟨U, hU, hmin⟩ := exists_isMinOn_constraintSet_inter hG α V hne
  rw [Set.inter_eq_left.2 hsub] at hU hmin
  exact ⟨U, hU, hmin⟩

/-- The minimal fields of a constraint set inside `𝒪` form a compact set. -/
theorem isCompact_setOf_isMinimal (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hsub : constraintSet hr D W hG α V ⊆ avgDomainOn hr W V) :
    IsCompact {U | IsMinimal hr D W hG α V U} := by
  have hK : IsCompact (constraintSet hr D W hG α V) := by
    rw [← Set.inter_eq_left.2 hsub]
    exact isCompact_constraintSet_inter hG α V
  rcases (constraintSet hr D W hG α V).eq_empty_or_nonempty with h | h
  · have : {U | IsMinimal hr D W hG α V U} = ∅ := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, IsMinimal, h, false_and]
    rw [this]
    exact isCompact_empty
  · obtain ⟨U₀, hU₀, hmin₀⟩ := hK.exists_isMinOn h SupportField.continuous_action.continuousOn
    have e : {U | IsMinimal hr D W hG α V U} =
        constraintSet hr D W hG α V ∩ SupportField.action ⁻¹' Set.Iic (SupportField.action U₀) := by
      ext U
      refine ⟨fun hU ↦ ⟨hU.1, isMinOn_iff.1 hU.2 U₀ hU₀⟩,
        fun hU ↦ ⟨hU.1, isMinOn_iff.2 fun U' hU' ↦ ?_⟩⟩
      exact (Set.mem_Iic.1 hU.2).trans (isMinOn_iff.1 hmin₀ U' hU')
    rw [e]
    exact hK.inter_right (isClosed_Iic.preimage SupportField.continuous_action)

end Problem

end WilsonLoop

end CoreLean
