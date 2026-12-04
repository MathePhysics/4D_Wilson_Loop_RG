import CoreLean.WilsonLoop.Proof.IteratedAverage
import CoreLean.WilsonLoop.Core.RegularFields
import CoreLean.StraightExtension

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
  These averages are upstream's `CoreLean.MultiscaleAverages.Mpow` on its lattices
  `nn h m_𝕋 k j = cellNum j` (`CoreLean.WilsonLoop.toConfig_fieldAverage_cast`, in
  `Core/MultiscaleBridge.lean`).
* The operator `Q(U)` of `def:operators` (the relative averages of `def:relative-average`) is not
  formalised on the lattice of `CoreLean.WilsonLoop`: criticality is defined for a given family
  `Q` of maps from `1`-forms to any type with a zero, to be instantiated with the relative average.

## The domain of the averages and the closedness of the constraint set

The average is not continuous: it jumps where a loop leaves the ball of radius `r_G`
(`def:average`, l.1036-1051).  The set `𝔙_W(V)` is therefore not closed in general.  The
constraints of `𝔙_W(V)` read the averages `M^i(U)(c)` only at the bonds `c` of the layers with
both ends in `W`, and only at the orders `i` of the layers.  By the **locality of the average**
(`CoreLean.WilsonLoop.continuousOn_blockAverage_apply`; `def:block-paths`: the paths of a bond
`c` run in the two blocks `B(c₋) ∪ B(c₊)`), `M^{i+1}(U)(c)` reads `M^i(U)` only on the bonds of
the two blocks of `c`, and so `M^i(U)(c)` reads only the averages of the orders `l + 1 ≤ i` at
the bonds of `T^{(l+1)}` with both ends in the blocks `B^i(c₋) ∪ B^i(c₊)` of order `i`
(`CoreLean.WilsonLoop.Scales.bondCells`).  The set `fineAvgDomainOn X i` of the fine fields at
which these averages take the first branch of `eq:average`, for a union `X` of cells of
`T^{(i)}`, is closed, and the averages read are continuous on it
(`CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn`).  The domain
`𝒪_W = layerAvgDomain D W` asks it on the blocks of every bond of a layer with both ends in `W`,
and nowhere else; it is closed for every sequence and every `W`
(`CoreLean.WilsonLoop.isClosed_layerAvgDomain`).

In the Core every estimate concerns fields in `𝒪` (the remark after `def:average`, and
`lem:average-domain`).  That `𝔘_W(α)` lies in `𝒪_W` for `α ≤ c₂`, uniformly in the order, is
`CoreLean.WilsonLoop.extend_mem_layerAvgDomain` (with `prop:regular-averages`(ii)), for a sequence
with `RM ≥ 2L`, `W` a union of cells of `T^{(j)}` and `Ω_{j+1} = ∅`; the existence
theorem here takes the inclusion as a hypothesis.  (An earlier `𝒪_W` asked the first branch at
every bond of `T^{(i)}`, `i ≤ j`, with both ends in `W`; near `∂W`, where a field of `𝔘_W(α)` is
only known to have plaquettes at most `α`, this needed a smallness condition depending on `j`.)

The global set `CoreLean.WilsonLoop.avgDomain` (the first branch at every bond of every step) is
kept for the iterated average itself (`CoreLean.WilsonLoop.continuousOn_averagePow`); it is not
used for the problem on a support, since it asks the first branch at bonds the constraints do
not read, where it fails in general.

## Main definitions

* `CoreLean.WilsonLoop.GField.cast`: a gauge field transported along an equality of sizes.
* `CoreLean.Config.AvgLoopsAt`, `CoreLean.Config.AvgLoopsIn`,
  `CoreLean.WilsonLoop.avgDomain`: `𝒪_c` for one bond, `⋂_c 𝒪_c` for one step, and the global
  set for `k` steps.
* `CoreLean.WilsonLoop.blockPair`: the sites of the two blocks `B(c₋) ∪ B(c₊)` of a bond.
* `CoreLean.WilsonLoop.Data`, `CoreLean.WilsonLoop.Data.background`.
* `CoreLean.WilsonLoop.fieldAverage S hr j`: `M^j` from the fine lattice to `T^{(j)}`.
* `CoreLean.WilsonLoop.fineAvgDomainOn`: the domain of the averages read on a set `X` up to the
  order `j`.
* `CoreLean.WilsonLoop.layerAvgDomain`, `CoreLean.WilsonLoop.avgDomainOn`: the domain `𝒪_W` of
  the averages read by the constraints of the layers, for fine fields and for fields on `W`.
* `CoreLean.WilsonLoop.dataPlaqField`, `CoreLean.WilsonLoop.IsRegularData`: the data with the
  averages on the outer bonds of the plaquettes, and regular data on `W` (`def:regular-data`).
* `CoreLean.WilsonLoop.fieldsWithData`: `𝔙_W(V)`.
* `CoreLean.WilsonLoop.constraintSet`: `𝔘_W(α) ∩ 𝔙_W(V)`.
* `CoreLean.WilsonLoop.IsMinimal`, `CoreLean.WilsonLoop.IsCritical`: `def:minimal` on `W`.
* `CoreLean.WilsonLoop.MinimiserExists`: the statement of `thm:minimiser`(i) on `W`, as a `Prop`.

## Main results

* `CoreLean.WilsonLoop.continuousOn_hol_lpathZ`, `CoreLean.WilsonLoop.isClosed_inter_avgLoopsAt`,
  `CoreLean.WilsonLoop.continuousOn_blockAverage_apply`: the locality of the loops and of the
  average at a bond.
* `CoreLean.WilsonLoop.averagePow_succ'`, `CoreLean.WilsonLoop.fieldAverage_succ`:
  `M^{i+1} = M ∘ M^i`.
* `CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn`: the domain of the averages
  read on a union of cells is closed and the averages read are continuous on it.
* `CoreLean.WilsonLoop.isClosed_layerAvgDomain`,
  `CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain`: the same for `𝒪_W`.
* `CoreLean.WilsonLoop.isClosed_constraintSet_inter`,
  `CoreLean.WilsonLoop.isCompact_constraintSet_inter`: `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is compact.
* `CoreLean.WilsonLoop.exists_isMinOn_constraintSet_inter`: the action attains its minimum on it
  when it is nonempty.
* `CoreLean.WilsonLoop.exists_isMinimal_of_nonempty`: if `𝔘_W(α) ∩ 𝔙_W(V)` is nonempty and lies in
  `𝒪_W`, a minimal field exists.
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

/-- The average with the logarithm on the ball of radius `r < 1` depends continuously on a
parameter on a set on which the transports depend continuously on it and every loop lies in the
ball. -/
theorem continuousOn_avg_inBall_of_continuousOn {α : Type*} [TopologicalSpace α] {r : ℝ}
    (hr : r < 1) {s : Set α} {g : α → ∀ x, P x → GLN} {h : α → ι → GLN}
    {g' : α → ∀ x, P' x → GLN} {k : α → GLN} (hg : ∀ x Γ, ContinuousOn (fun a ↦ g a x Γ) s)
    (hh : ∀ x, ContinuousOn (fun a ↦ h a x) s) (hg' : ∀ x Γ', ContinuousOn (fun a ↦ g' a x Γ') s)
    (hk : ContinuousOn k s)
    (hs : ∀ a ∈ s, ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ')) :
    ContinuousOn (fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a)) s := by
  have hl : ∀ x Γ Γ', ContinuousOn
      (fun a ↦ ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) s :=
    fun x Γ Γ' ↦ Units.continuous_val.comp_continuousOn
      ((((hg x Γ).mul (hh x)).mul (hg' x Γ').inv).mul hk.inv)
  have hlog : ∀ x Γ Γ', ContinuousOn
      (fun a ↦ LogM ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) s :=
    fun x Γ Γ' ↦ (continuousOn_LogM hr).comp (hl x Γ Γ') fun a ha ↦ hs a ha x Γ Γ'
  have hβ : ContinuousOn (fun a ↦ beta logU (g a) (h a) (g' a) (k a)) s := by
    refine continuousOn_finsetSum _ fun x _ ↦ continuousOn_finsetSum _ fun Γ _ ↦
      continuousOn_finsetSum _ fun Γ' _ ↦ ?_
    exact ((hlog x Γ Γ').const_smul (1 / Complex.I : ℂ)).const_smul (wt P P' x)
  have hf : ContinuousOn (fun a ↦ expU (Complex.I • beta logU (g a) (h a) (g' a) (k a)) * k a)
      s :=
    (continuous_expU.comp_continuousOn (hβ.const_smul Complex.I)).mul hk
  refine hf.congr fun a ha ↦ ?_
  simp only [avg]
  split_ifs with h'
  · rfl
  · exact absurd (hs a ha) h'

/-- The average with the logarithm on the ball of radius `r < 1` depends continuously on
transports which depend continuously on a parameter, on the set of the parameters at which every
loop lies in the ball. -/
theorem continuousOn_avg_inBall {α : Type*} [TopologicalSpace α] {r : ℝ} (hr : r < 1)
    {g : α → ∀ x, P x → GLN} {h : α → ι → GLN} {g' : α → ∀ x, P' x → GLN} {k : α → GLN}
    (hg : ∀ x Γ, Continuous fun a ↦ g a x Γ) (hh : ∀ x, Continuous fun a ↦ h a x)
    (hg' : ∀ x Γ', Continuous fun a ↦ g' a x Γ') (hk : Continuous k) :
    ContinuousOn (fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a))
      {a | ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ')} :=
  continuousOn_avg_inBall_of_continuousOn hr (fun x Γ ↦ (hg x Γ).continuousOn)
    (fun x ↦ (hh x).continuousOn) (fun x Γ' ↦ (hg' x Γ').continuousOn) hk.continuousOn
    fun _ ha ↦ ha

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

/-! ### Locality of the average -/

section Locality

open AverageHolo BlockPaths LatticePaths AxialReference

variable {G : GaugeGroup N} {n : ℕ}

/-- The loops `ℓ_c(x, Γ, Γ')` of the bond `c` of the coarse lattice from `y` in the direction
`μ` lie in the ball of radius `r` about `1`: the configuration lies in `𝒪_c` (Core,
`def:average`). -/
def _root_.CoreLean.Config.AvgLoopsAt (r : ℝ) (L : ℕ) (U : Config N (L * n)) (μ : Fin 4)
    (y : Site n) : Prop :=
  ∀ (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
    Average.InBall r (U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ'))

theorem _root_.CoreLean.Config.avgLoopsIn_iff_forall_avgLoopsAt {r : ℝ} {L : ℕ}
    {U : Config N (L * n)} : U.AvgLoopsIn r L ↔ ∀ μ y, U.AvgLoopsAt r L μ y :=
  Iff.rfl

/-- The fine sites of the two blocks `B(c₋) ∪ B(c₊)` of the bond `c` of the coarse lattice from
`y` in the direction `μ` (Core, `def:average`, `def:block-paths`). -/
def blockPair (L : ℕ) [NeZero (L * n)] (μ : Fin 4) (y : Site n) (w : Site (L * n)) : Prop :=
  Bm (scaleSite L y) (L / 2) w ∨ Bp (scaleSite L y) (L / 2) μ w

/-- The transport along a path depends continuously on a parameter if the values of the field on
the bonds of the path do. -/
theorem continuousOn_hol_of_forall {X : Type*} [TopologicalSpace X] {m : ℕ} [NeZero m]
    {f : X → GField G m} {s : Set X} {P : Site m → Prop}
    (hf : ∀ σ w, P w → P (w + unit m σ) → ContinuousOn (fun a ↦ f a σ w) s) :
    ∀ γ : List (Bond m), (∀ t ∈ γ, P t.site ∧ P t.plus) →
      ContinuousOn (fun a ↦ (f a).toConfig.hol γ) s
  | [], _ => continuousOn_const
  | t :: γ, hγ => by
    simp only [LatticePaths.hol_cons]
    refine ContinuousOn.mul ?_ (continuousOn_hol_of_forall hf γ fun t' ht' ↦
      hγ t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨hs, hp⟩ := hγ t List.mem_cons_self
    obtain ⟨w, σ, b⟩ := t
    cases b
    · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at hs hp
      simp only [Config.val, Bool.false_eq_true, ↓reduceIte, GField.toConfig]
      exact (continuous_subtype_val.comp_continuousOn
        (hf σ (w - unit m σ) hp (by rwa [sub_add_cancel]))).inv
    · simp only [Bond.plus, ↓reduceIte] at hs hp
      simp only [Config.val, ↓reduceIte, GField.toConfig]
      exact continuous_subtype_val.comp_continuousOn (hf σ w hs hp)



section Block

/-- If a closed set `K` meets each of the sets `T i` in a closed set, it meets their intersection
in a closed set. -/
theorem isClosed_inter_iInter_of_inter {X : Type*} {ι : Sort*} [TopologicalSpace X] {K : Set X}
    {T : ι → Set X} (hK : IsClosed K) (h : ∀ i, IsClosed (K ∩ T i)) :
    IsClosed (K ∩ ⋂ i, T i) := by
  have e : K ∩ ⋂ i, T i = K ∩ ⋂ i, (K ∩ T i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨h.1, fun i ↦ ⟨h.1, h.2 i⟩⟩, fun h ↦ ⟨h.1, fun i ↦ (h.2 i).2⟩⟩
  rw [e]
  exact hK.inter (isClosed_iInter h)

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {L : ℕ} [NeZero (L * n)]

/-- For an odd `L`, the paths of `def:block-paths` of a bond `c` and the bond `[c]` itself run in
the two blocks `B(c₋) ∪ B(c₊)`. -/
theorem blockPair_of_mem_blockPaths (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (μ : Fin 4)
    (y : Site n) :
    ∀ x : Pts (L / 2),
      (∀ Γ, ∀ t ∈ stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0,
        blockPair L μ y t.site ∧ blockPair L μ y t.plus) ∧
      (∀ t ∈ segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ),
        blockPair L μ y t.site ∧ blockPair L μ y t.plus) ∧
      (∀ Γ', ∀ t ∈ stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x)
          (ordG (L / 2) x Γ') 0, blockPair L μ y t.site ∧ blockPair L μ y t.plus) ∧
      (∀ t ∈ segZ μ (scaleSite L y) (L : ℤ),
        blockPair L μ y t.site ∧ blockPair L μ y t.plus) := by
  obtain ⟨h, rfl⟩ := hL
  have hn2 : 4 * h + 2 ≤ (2 * h + 1) * n := by omega
  unfold blockPair
  generalize hk : (2 * h + 1) / 2 = k
  obtain rfl : h = k := by omega
  intro x
  have hnd : ∀ Γ, (ordG h x Γ).Nodup := fun Γ ↦ (ordG_perm h x Γ).nodup_iff.2 (by decide)
  refine ⟨fun Γ ↦ (StraightExtension.paths_in hn2 μ (offP_inM h x) _ (hnd Γ)).1,
    (StraightExtension.paths_in hn2 μ (offP_inM h x) [] List.nodup_nil).2.2,
    fun Γ' ↦ (StraightExtension.paths_in hn2 μ (offP_inM h x) _ (hnd Γ')).2.1, ?_⟩
  have := (StraightExtension.paths_in (y := scaleSite (2 * h + 1) y) hn2 μ (inM_zero h) []
    List.nodup_nil).2.2
  rwa [ofs_zero] at this

variable {X : Type*} [TopologicalSpace X] {f : X → GField G (L * n)} {s : Set X}

omit [CompactSpace G.carrier] in
/-- **Locality of the loops of a bond**: the holonomies of the loops of the bond `c` depend
continuously on a parameter if the values of the field on the bonds of `B(c₋) ∪ B(c₊)` do. -/
theorem continuousOn_hol_lpathZ (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (μ : Fin 4) (y : Site n)
    (hf : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      ContinuousOn (fun a ↦ f a σ w) s) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    ContinuousOn (fun a ↦ (f a).toConfig.hol
      (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ')) s := by
  obtain ⟨h1, h2, h3, h4⟩ := blockPair_of_mem_blockPaths hL hn μ y x
  simp only [← loop_eq_holZ, Average.loop]
  exact (((continuousOn_hol_of_forall hf _ (h1 Γ)).mul
    (continuousOn_hol_of_forall hf _ h2)).mul
    (continuousOn_hol_of_forall hf _ (h3 Γ')).inv).mul (continuousOn_hol_of_forall hf _ h4).inv

omit [CompactSpace G.carrier] in
/-- The parameters at which the loops of a bond lie in the ball form a closed subset of a closed
set on which the values of the field on the bonds of the two blocks are continuous. -/
theorem isClosed_inter_avgLoopsAt (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (μ : Fin 4) (y : Site n)
    (hs : IsClosed s) (hf : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      ContinuousOn (fun a ↦ f a σ w) s) :
    IsClosed (s ∩ {a | (f a).toConfig.AvgLoopsAt r L μ y}) := by
  simp only [Config.AvgLoopsAt, Set.ofPred_forall]
  refine isClosed_inter_iInter_of_inter hs fun x ↦ isClosed_inter_iInter_of_inter hs fun Γ ↦
    isClosed_inter_iInter_of_inter hs fun Γ' ↦ ?_
  exact (continuousOn_hol_lpathZ hL hn μ y hf x Γ Γ').preimage_isClosed_of_isClosed hs
    (isClosed_le ((Units.continuous_val.sub continuous_const).norm) continuous_const)

/-- **Locality of the average**: the value `M(U)(c)` of the average at a bond `c` depends
continuously on a parameter on a set on which the values of the field on the bonds of the two
blocks `B(c₋) ∪ B(c₊)` are continuous and the loops of `c` lie in the ball of radius `r_G`. -/
theorem continuousOn_blockAverage_apply (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (μ : Fin 4)
    (y : Site n) (hf : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      ContinuousOn (fun a ↦ f a σ w) s) (hs : ∀ a ∈ s, (f a).toConfig.AvgLoopsAt r L μ y) :
    ContinuousOn (fun a ↦ blockAverage G hr L (f a) μ y) s := by
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  simp only [Function.comp_def, coe_blockAverage_apply, Config.blockAverage, avgG, avgZ]
  have hp := blockPair_of_mem_blockPaths hL hn μ y
  refine Average.continuousOn_avg_inBall_of_continuousOn hr.lt_one
    (fun x Γ ↦ continuousOn_hol_of_forall hf _ ((hp x).1 Γ))
    (fun x ↦ continuousOn_hol_of_forall hf _ (hp x).2.1)
    (fun x Γ' ↦ continuousOn_hol_of_forall hf _ ((hp x).2.2.1 Γ'))
    (continuousOn_hol_of_forall hf _ (hp (fun _ ↦ 0)).2.2.2) fun a ha x Γ Γ' ↦ ?_
  rw [loop_eq_holZ]
  exact hs a ha x Γ Γ'

end Block

end Locality

section Succ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero L]

/-- The average commutes with the transport along an equality of sizes. -/
theorem blockAverage_cast {p p' : ℕ} [NeZero p] [NeZero p'] (h : p = p') (V : GField G (L * p)) :
    blockAverage G hr L (V.cast (congrArg (L * ·) h)) = (blockAverage G hr L V).cast h := by
  subst h
  rfl

/-- The iterated average commutes with the transport along an equality of sizes. -/
theorem averagePow_cast {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') (k : ℕ)
    (V : GField G (fineSize L m k)) :
    averagePow G hr L k (V.cast (congrArg (fineSize L · k) h)) =
      (averagePow G hr L k V).cast h := by
  subst h
  rfl

omit [NeZero L] in
/-- The lattice `k + 1` steps finer than the lattice with `n` sites per side is the lattice `k`
steps finer than the lattice with `L n` sites per side. -/
theorem fineSize_succ_eq (n k : ℕ) : fineSize L n (k + 1) = fineSize L (L * n) k := by
  rw [fineSize_eq, fineSize_eq, pow_succ, mul_assoc]

/-- **`M^{k+1} = M ∘ M^k`**: the last step of the iterated average is a block average. -/
theorem averagePow_succ' {n : ℕ} [NeZero n] (k : ℕ) (V : GField G (fineSize L n (k + 1))) :
    averagePow G hr L (k + 1) V =
      blockAverage G hr L (averagePow G hr L (n := L * n) k (V.cast (fineSize_succ_eq L n k))) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [averagePow_succ, ih, averagePow_succ]
    congr 2
    exact (blockAverage_cast hr L (fineSize_succ_eq L n k) V).symm

end Succ


/-! ### The averages from the fine lattice -/

namespace Scales

variable (S : Scales)

instance : NeZero S.L := ⟨S.L_pos.ne'⟩

/-- The lattice `j` steps finer than `T^{(j)}` is the fine lattice. -/
theorem fineSize_cellNum {j : ℕ} (hj : j ≤ S.mT + S.k) :
    S.size = fineSize S.L (S.cellNum j) j := by
  rw [fineSize_eq, S.L_pow_mul_cellNum hj]

end Scales

/-! ### The blocks of the two ends of a bond -/

section Blocks

open AxialReference Blocks

variable {h p : ℕ} [NeZero p]

/-- A point of the block `B(c₋)` of `c₋ = L y`, `L = 2h + 1`, lies in the block of `y`. -/
theorem blockIdx_of_bm [NeZero ((2 * h + 1) * p)] {y : Site p} {w : Site ((2 * h + 1) * p)}
    (hw : Bm (scaleSite (2 * h + 1) y) h w) (σ : Fin 4) :
    blockIdx (2 * h + 1) p (w σ) = y σ := by
  rw [← cd_sub_blockCtr_le_iff_eq rfl (odd_two_mul_add_one h),
    show (2 * h + 1 - 1) / 2 = h by omega]
  have e : w σ - blockCtr (2 * h + 1) (y σ) =
      ((rep (scaleSite (2 * h + 1) y) h w σ : ℤ) : ZMod ((2 * h + 1) * p)) := by
    rw [rep_cast]
    rfl
  rw [e]
  refine (cd_intCast_le _).trans ?_
  have h1 := hw σ
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  constructor <;> omega

/-- A point of the block `B(c₊)` of `c₊ = L (y + e_μ)` lies in the block of `y + e_μ`. -/
theorem blockIdx_of_bp [NeZero ((2 * h + 1) * p)] {y : Site p} {μ : Fin 4}
    {w : Site ((2 * h + 1) * p)} (hw : Bp (scaleSite (2 * h + 1) y) h μ w) (σ : Fin 4) :
    blockIdx (2 * h + 1) p (w σ) = (y + unit p μ) σ := by
  rw [← cd_sub_blockCtr_le_iff_eq rfl (odd_two_mul_add_one h),
    show (2 * h + 1 - 1) / 2 = h by omega]
  by_cases hσ : σ = μ
  · subst hσ
    have hc : blockCtr (2 * h + 1) ((y + unit p σ) σ) =
        (((2 * h + 1 : ℕ) * ((y σ).val + 1 : ℕ) : ℤ) : ZMod ((2 * h + 1) * p)) := by
      refine blockCtr_eq_intCast rfl ?_
      simp [unit]
    have e : w σ - blockCtr (2 * h + 1) ((y + unit p σ) σ) =
        ((rep (scaleSite (2 * h + 1) y) h w σ - (2 * h + 1 : ℕ) : ℤ) :
          ZMod ((2 * h + 1) * p)) := by
      rw [hc, Int.cast_sub, rep_cast]
      simp only [scaleSite]
      push_cast
      ring
    rw [e]
    refine (cd_intCast_le _).trans ?_
    have h1 := (hw σ).2 rfl
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    push_cast
    constructor <;> omega
  · have e : w σ - blockCtr (2 * h + 1) ((y + unit p μ) σ) =
        ((rep (scaleSite (2 * h + 1) y) h w σ : ℤ) : ZMod ((2 * h + 1) * p)) := by
      rw [rep_cast, Pi.add_apply, unit, Pi.single_eq_of_ne hσ, add_zero]
      rfl
    rw [e]
    refine (cd_intCast_le _).trans ?_
    have h1 := (hw σ).1 hσ
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    constructor <;> omega

end Blocks

/-! ### Sites transported along an equality of sizes -/

namespace GField

variable {G : GaugeGroup N} {n n' : ℕ}

/-- The value of a transported field at a site is the value of the field at the transported
site. -/
theorem cast_apply [NeZero n] (h : n = n') (V : GField G n) (μ : Fin 4) (x : Site n') :
    V.cast h μ x = V μ fun σ ↦ ((x σ).val : ZMod n) := by
  subst h
  simp only [cast_rfl, ZMod.natCast_zmod_val]

end GField

/-- The transport of a site along an equality of sizes commutes with the steps. -/
theorem natCast_val_add_unit {n n' : ℕ} [NeZero n] (h : n = n') (x : Site n) (μ : Fin 4) :
    (fun σ ↦ (((x + unit n μ) σ).val : ZMod n')) = (fun σ ↦ ((x σ).val : ZMod n')) + unit n' μ := by
  subst h
  simp only [ZMod.natCast_zmod_val]

/-- A site of one of the two blocks of a bond lies in the block of one of the ends of the bond,
for an odd `L`. -/
theorem blockIdx_of_blockPair {L p : ℕ} (hL : Odd L) [NeZero p] [NeZero (L * p)] {μ : Fin 4}
    {y : Site p} {w : Site (L * p)} (hw : blockPair L μ y w) :
    (∀ σ, blockIdx L p (w σ) = y σ) ∨ ∀ σ, blockIdx L p (w σ) = (y + unit p μ) σ := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  unfold blockPair at hw
  rw [hh] at hw
  rcases hw with hw | hw
  · exact Or.inl (blockIdx_of_bm hw)
  · exact Or.inr (blockIdx_of_bp hw)

/-! ### The averages of the orders read on a set -/

section FieldAverage

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- The lattices `T^{(i)}`, `i ≤ k`, have at least two points per side: `2L + 2 ≤ L ℓ_𝕋/a_i`. -/
theorem Scales.two_mul_L_add_two_le {i : ℕ} (hi : i ≤ S.k) :
    2 * S.L + 2 ≤ S.L * S.cellNum i := by
  have hp : S.L ≤ S.L ^ (S.mT + S.k - i) :=
    Nat.le_self_pow (by have := S.one_le_mT; omega) _
  have h3 := S.three_le_L
  unfold Scales.cellNum
  nlinarith

/-- The point of `T^{(i)}` of a site of the lattice `L (ℓ_𝕋/a_{i+1})` lies, as a fine site, in
the cell of `T^{(i+1)}` of the block of `T^{(i+1)}` of the site: the cells of the scales are
nested. -/
theorem Scales.cubeOf_centre_natCast_val {i : ℕ} (hi : i + 1 ≤ S.k)
    (w : Site (S.L * S.cellNum (i + 1))) :
    (S.cells (i + 1) hi).cubeOf
        ((S.cells i (by omega)).centre fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) =
      fun σ ↦ blockIdx S.L (S.cellNum (i + 1)) (w σ) := by
  funext σ
  have h1 : S.L ^ i * S.cellNum i = S.size := S.L_pow_mul_cellNum (by omega)
  have h2 : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  have hv : (((w σ).val : ZMod (S.cellNum i))).val = (w σ).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((w σ).val_lt.trans_eq h2)]
  change blockIdx (S.L ^ (i + 1)) (S.cellNum (i + 1))
    (blockCtr (S.L ^ i) ((w σ).val : ZMod (S.cellNum i)) : ZMod S.size) = _
  rw [pow_succ, ← blockIdx_blockIdx h1 h2 S.odd_L.pow S.odd_L, blockIdx_blockCtr h1 S.odd_L.pow]
  simp only [blockIdx, hv]

/-- If `W` is a union of cells of `T^{(j)}` and both ends of a bond of `T^{(i+1)}`, `i + 1 ≤ j`,
are centres in `W`, then the sites of `T^{(i)}` of the two blocks of the bond are centres in
`W`. -/
theorem Scales.centre_natCast_val_mem {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {μ : Fin 4}
    {y : Site (S.cellNum (i + 1))} (hy : (S.cells (i + 1) (by omega)).centre y ∈ W)
    (hy' : (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W)
    {w : Site (S.L * S.cellNum (i + 1))} (hw : blockPair S.L μ y w) :
    (S.cells i (by omega)).centre (fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) ∈ W := by
  have hik : i + 1 ≤ S.k := by omega
  have hW' : (S.cells (i + 1) hik).IsUnion W := hW.of_dvd (Scales.grid_side_dvd _ _ hij)
  have hc := S.cubeOf_centre_natCast_val hik w
  rcases blockIdx_of_blockPair S.odd_L hw with h | h
  · refine hW' _ hy (CubeGrid.mem_sites.2 ?_)
    rw [hc]
    exact (funext h).trans (CubeGrid.cubeOf_centre (g := S.cells (i + 1) hik) y).symm
  · refine hW' _ hy' (CubeGrid.mem_sites.2 ?_)
    rw [hc]
    exact (funext h).trans (CubeGrid.cubeOf_centre (g := S.cells (i + 1) hik) _).symm

/-- The average `M^j` of order `j` of a gauge field on the fine lattice, a gauge field on
`T^{(j)}` (Core, `def:average`). -/
def fieldAverage (j : ℕ) (hj : j ≤ S.k) (V : GField G S.size) : GField G (S.cellNum j) :=
  averagePow G hr S.L j (V.cast (S.fineSize_cellNum (by omega)))

/-- **`M^{i+1} = M ∘ M^i`** for the averages of the fine lattice. -/
theorem fieldAverage_succ {i : ℕ} (hi : i + 1 ≤ S.k) (V : GField G S.size) :
    fieldAverage S hr (i + 1) hi V = blockAverage G hr S.L
      ((fieldAverage S hr i (by omega) V).cast (S.L_mul_cellNum_succ (by omega)).symm) := by
  unfold fieldAverage
  rw [averagePow_succ', ← averagePow_cast hr S.L (S.L_mul_cellNum_succ (by omega)).symm,
    GField.cast_cast, GField.cast_cast]

/-- **The domain of the averages read on a set `W` of fine sites up to the order `j`** (Core,
`def:average`, l.1036-1053): the fields of the fine lattice at which, for every order
`i + 1 ≤ j`, the average of order `i + 1` takes the first branch of `eq:average` at every bond of
`T^{(i+1)}` both of whose ends are centres in `W`; that is, `⋂_c 𝒪_c` over these bonds `c`, for
the field `M^i(U)` of `T^{(i)}`.  It reads neither the orders above `j` nor the bonds with an end
off `W`.  When `W` is a union of cells of `T^{(j)}`, it is closed and the averages of the orders
`i ≤ j` at the bonds of `T^{(i)}` with both ends in `W` are continuous on it
(`CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn`). -/
def fineAvgDomainOn (W : Finset (Site S.size)) (j : ℕ) (hj : j ≤ S.k) :
    Set (GField G S.size) :=
  {V | ∀ i (hi : i < j) (μ : Fin 4) (y : Site (S.cellNum (i + 1))),
    (S.cells (i + 1) (by omega)).centre y ∈ W →
      (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W →
        ((fieldAverage S hr i (by omega) V).cast
          (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L μ y}

theorem fineAvgDomainOn_zero (W : Finset (Site S.size)) :
    fineAvgDomainOn S hr W 0 (Nat.zero_le _) = Set.univ :=
  Set.eq_univ_of_forall fun _ i hi ↦ absurd hi (Nat.not_lt_zero i)

theorem fineAvgDomainOn_succ (W : Finset (Site S.size)) {m : ℕ} (hm : m + 1 ≤ S.k) :
    fineAvgDomainOn S hr W (m + 1) hm = fineAvgDomainOn S hr W m (by omega) ∩
      ⋂ (μ : Fin 4) (y : Site (S.cellNum (m + 1)))
        (_ : (S.cells (m + 1) hm).centre y ∈ W)
        (_ : (S.cells (m + 1) hm).centre (y + unit _ μ) ∈ W),
        {V | ((fieldAverage S hr m (by omega) V).cast
          (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L μ y} := by
  ext V
  simp only [fineAvgDomainOn, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (by omega), fun μ y hy hy' ↦ h m (by omega) μ y hy hy'⟩,
    fun h i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact h.1 i hi
  · exact h.2

theorem fineAvgDomainOn_anti (W : Finset (Site S.size)) {m j : ℕ} (hmj : m ≤ j) (hj : j ≤ S.k) :
    fineAvgDomainOn S hr W j hj ⊆ fineAvgDomainOn S hr W m (hmj.trans hj) :=
  fun _ hV i hi ↦ hV i (by omega)

/-- The domain of the averages read on a set is antitone in the set: a smaller set reads fewer
bonds. -/
theorem fineAvgDomainOn_subset_of_subset {X W : Finset (Site S.size)} (h : X ⊆ W) {j : ℕ}
    (hj : j ≤ S.k) : fineAvgDomainOn S hr W j hj ⊆ fineAvgDomainOn S hr X j hj :=
  fun _ hV i hi μ y hy hy' ↦ hV i hi μ y (h hy) (h hy')

/-- **The domain of the averages read on `W` is closed, and the averages read are continuous on
it**: if `W` is a union of cells of `T^{(j)}`, then `fineAvgDomainOn W m` is closed for `m ≤ j`,
and for `i ≤ m` the value `M^i(U)(c)` at a bond `c` of `T^{(i)}` with both ends in `W` is a
continuous function of `U` on it.  The proof is the locality of the average
(`CoreLean.WilsonLoop.continuousOn_blockAverage_apply`): `M^{i+1}(U)(c)` reads `M^i(U)` only on
the bonds of the two blocks of `c`, whose ends are centres in `W`. -/
theorem isClosed_fineAvgDomainOn_and_continuousOn {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) :
    ∀ m (hm : m ≤ j), IsClosed (fineAvgDomainOn S hr W m (hm.trans hj)) ∧
      ∀ i (hi : i ≤ m) (μ : Fin 4) (y : Site (S.cellNum i)),
        (S.cells i (by omega)).centre y ∈ W → (S.cells i (by omega)).centre (y + unit _ μ) ∈ W →
          ContinuousOn (fun V ↦ fieldAverage S hr i (by omega) V μ y)
            (fineAvgDomainOn S hr W m (hm.trans hj))
  | 0, _ => by
    rw [fineAvgDomainOn_zero]
    refine ⟨isClosed_univ, fun i hi μ y _ _ ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    exact ((continuous_apply y).comp ((continuous_apply μ).comp
      (GField.continuous_cast _))).continuousOn
  | m + 1, hm => by
    obtain ⟨hC, hc⟩ := isClosed_fineAvgDomainOn_and_continuousOn hj hW m (by omega)
    have hmk : m + 1 ≤ S.k := by omega
    have hn : 2 * S.L + 2 ≤ S.L * S.cellNum (m + 1) := S.two_mul_L_add_two_le hmk
    have h2 : S.L * S.cellNum (m + 1) = S.cellNum m := S.L_mul_cellNum_succ (by omega)
    have hf : ∀ (μ : Fin 4) (y : Site (S.cellNum (m + 1))),
        (S.cells (m + 1) hmk).centre y ∈ W → (S.cells (m + 1) hmk).centre (y + unit _ μ) ∈ W →
        ∀ σ w, blockPair S.L μ y w → blockPair S.L μ y (w + unit _ σ) →
          ContinuousOn (fun V ↦ (fieldAverage S hr m (by omega) V).cast h2.symm σ w)
            (fineAvgDomainOn S hr W m (by omega)) := by
      intro μ y hy hy' σ w hw hw'
      simp only [GField.cast_apply]
      refine hc m le_rfl σ _ (S.centre_natCast_val_mem hj hW (by omega) hy hy' hw) ?_
      convert S.centre_natCast_val_mem hj hW (by omega) hy hy' hw' using 2
      exact congrArg _ (natCast_val_add_unit h2 w σ).symm
    rw [fineAvgDomainOn_succ S hr W hmk]
    refine ⟨?_, fun i hi μ y hy hy' ↦ ?_⟩
    · refine isClosed_inter_iInter_of_inter hC fun μ ↦ isClosed_inter_iInter_of_inter hC fun y ↦
        isClosed_inter_iInter_of_inter hC fun hy ↦ isClosed_inter_iInter_of_inter hC fun hy' ↦ ?_
      exact isClosed_inter_avgLoopsAt S.odd_L hn μ y hC (hf μ y hy hy')
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact (hc i (by omega) μ y hy hy').mono Set.inter_subset_left
    obtain rfl : i = m + 1 := by omega
    have e : (fun V ↦ fieldAverage S hr (m + 1) (by omega) V μ y) = fun V ↦
        blockAverage G hr S.L ((fieldAverage S hr m (by omega) V).cast h2.symm) μ y :=
      funext fun V ↦ by rw [fieldAverage_succ]
    rw [e]
    refine continuousOn_blockAverage_apply hr S.odd_L hn μ y
      (fun σ w hw hw' ↦ (hf μ y hy hy' σ w hw hw').mono Set.inter_subset_left) fun V hV ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hV
    exact hV.2 μ y hy hy'

/-- The domain of the averages read on a union `W` of cells of `T^{(j)}` up to the order `j` is
closed. -/
theorem isClosed_fineAvgDomainOn {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) : IsClosed (fineAvgDomainOn S hr W j hj) :=
  (isClosed_fineAvgDomainOn_and_continuousOn S hr hj hW j le_rfl).1

/-- On the domain of the averages read on a union `W` of cells of `T^{(j)}`, the average of an
order `i ≤ j` at a bond of `T^{(i)}` with both ends in `W` is continuous. -/
theorem continuousOn_fieldAverage_apply {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i ≤ j) (μ : Fin 4) (y : Site (S.cellNum i))
    (hy : (S.cells i (by omega)).centre y ∈ W)
    (hy' : (S.cells i (by omega)).centre (y + unit _ μ) ∈ W) :
    ContinuousOn (fun V ↦ fieldAverage S hr i (by omega) V μ y) (fineAvgDomainOn S hr W j hj) :=
  (isClosed_fineAvgDomainOn_and_continuousOn S hr hj hW j le_rfl).2 i hij μ y hy hy'

/-- On the domain of the averages read on the blocks of order `i` of the ends of a bond `c` of
`T^{(i)}`, the average `M^i(U)(c)` is continuous. -/
theorem continuousOn_fieldAverage_bondCells {i : ℕ} (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) :
    ContinuousOn (fun V ↦ fieldAverage S hr i hi V b.1 b.2)
      (fineAvgDomainOn S hr (S.bondCells hi b) i hi) :=
  continuousOn_fieldAverage_apply S hr hi (S.isUnion_bondCells hi b) le_rfl b.1 b.2
    (S.centre_mem_bondCells_left hi b) (S.centre_mem_bondCells_right hi b)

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

/-- **The domain of the averages read by the constraints of `𝔙_W(V)`** (Core, `def:average` and
the remark after it, `def:regular-fields`(ii)): the fine fields at which, for every bond `c` of
a layer `Γ_i` with both ends in `W`, every average of an order `l + 1 ≤ i` takes the first branch
of `eq:average` at the bonds of `T^{(l+1)}` with both ends in the blocks `B^i(c₋) ∪ B^i(c₊)`
(`CoreLean.WilsonLoop.Scales.bondCells`).  By the locality of the average (`lem:average`(ii)),
these are the averages on which the constraint `M^i(U)(c) = V(c)` depends, and the only
ones: a bond of `T^{(l+1)}` which lies in no such pair of blocks is not read. -/
def layerAvgDomain : Set (GField G S.size) :=
  {V | ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W →
    (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
      V ∈ fineAvgDomainOn S hr (S.bondCells hi b) i hi}

@[simp]
theorem mem_layerAvgDomain {V : GField G S.size} :
    V ∈ layerAvgDomain hr D W ↔ ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
      (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
        V ∈ fineAvgDomainOn S hr (S.bondCells hi b) i hi :=
  Iff.rfl

/-- The domain of the averages read by the constraints on `W` is antitone in `W`. -/
theorem layerAvgDomain_anti {W' : Finset (Site S.size)} (h : W ⊆ W') :
    layerAvgDomain hr D W' ⊆ layerAvgDomain hr D W :=
  fun _ hV i hi b hb hb1 hb2 ↦ hV i hi b hb (h hb1) (h hb2)

/-- The fields on `W` whose continuation by `V₀` lies in the domain `layerAvgDomain` of the
averages read by the constraints of `𝔙_W(V)`, on which these constraints are continuous. -/
def avgDomainOn (V : Data G S) : Set (SupportField G W) :=
  {U | U.extend V.background ∈ layerAvgDomain hr D W}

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

/-! ### Closedness and existence

The constraints of `𝔙_W(V)` read the average `M^i(U)(c)` at the bonds `c` of the layers with both
ends in `W`, which is continuous on `layerAvgDomain` (`continuousOn_fieldAverage_layerAvgDomain`);
so the results below hold for every sequence of domains and every set `W`. -/

omit [CompactSpace G.carrier] in
/-- A bond of a layer of order `i > j` does not exist when `Ω_{j+1} = ∅`. -/
theorem DomainSeq.notMem_layerBonds_of_lt {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) {i : ℕ}
    (hi : i ≤ S.k) (hji : j < i) (b : Fin 4 × Site (S.cellNum i)) : b ∉ D.layerBonds i hi :=
  fun hb ↦ by
    have hsub : D.Ω i ⊆ ∅ := hΩ ▸ D.Ω_anti hji
    rcases (D.mem_layerBonds.1 hb).1 with h | h
    · exact Finset.notMem_empty _ (hsub h)
    · exact Finset.notMem_empty _ (hsub h)

/-- **The bridge from the domain read on `W` up to the order `j`**: if `W` is a union of cells of
`T^{(j)}` and `Ω_{j+1} = ∅`, then `fineAvgDomainOn W j ⊆ layerAvgDomain D W`, since the blocks of
a bond of a layer with both ends in `W` lie in `W` and its order is at most `j`. -/
theorem fineAvgDomainOn_subset_layerAvgDomain {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) (hΩ : D.Ω (j + 1) = ∅) :
    fineAvgDomainOn S hr W j hj ⊆ layerAvgDomain hr D W := by
  intro V hV i hi b hb hb1 hb2
  have hij : i ≤ j := not_lt.1 fun h ↦ D.notMem_layerBonds_of_lt hΩ hi h b hb
  exact fineAvgDomainOn_subset_of_subset S hr
    (S.bondCells_subset hi (hW.of_dvd (Scales.grid_side_dvd _ _ hij)) hb1 hb2) _
    (fineAvgDomainOn_anti S hr W hij hj hV)

variable (hr D W) in
/-- The domain of the averages read by the constraints is closed. -/
theorem isClosed_layerAvgDomain : IsClosed (layerAvgDomain hr D W) := by
  simp only [layerAvgDomain, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ isClosed_iInter fun b ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_fineAvgDomainOn S hr hi (S.isUnion_bondCells hi b)

/-- On the domain of the averages read by the constraints, the average `M^i(U)(c)` at a bond `c`
of the layer `Γ_i` with both ends in `W` is continuous. -/
theorem continuousOn_fieldAverage_layerAvgDomain {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi)
    (hb1 : (S.cells i hi).centre b.2 ∈ W) (hb2 : (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W) :
    ContinuousOn (fun V ↦ fieldAverage S hr i hi V b.1 b.2) (layerAvgDomain hr D W) :=
  (continuousOn_fieldAverage_bondCells S hr hi b).mono fun _ hV ↦ hV i hi b hb hb1 hb2

theorem isClosed_avgDomainOn (V : Data G S) : IsClosed (avgDomainOn hr D W V) :=
  (isClosed_layerAvgDomain hr D W).preimage (SupportField.continuous_extend _)

/-- `𝔙_W(V) ∩ 𝒪_W` is closed. -/
theorem isClosed_avgDomainOn_inter_fieldsWithData (V : Data G S) :
    IsClosed (avgDomainOn hr D W V ∩ fieldsWithData hr D W V) := by
  have hA := isClosed_avgDomainOn (hr := hr) (D := D) (W := W) V
  simp only [fieldsWithData, Set.ofPred_forall]
  refine isClosed_inter_iInter_of_inter hA fun i ↦ isClosed_inter_iInter_of_inter hA fun hi ↦
    isClosed_inter_iInter_of_inter hA fun b ↦ isClosed_inter_iInter_of_inter hA fun hb ↦
    isClosed_inter_iInter_of_inter hA fun hb1 ↦ isClosed_inter_iInter_of_inter hA fun hb2 ↦ ?_
  have hc : ContinuousOn (fun U : SupportField G W ↦
      fieldAverage S hr i hi (U.extend V.background) b.1 b.2) (avgDomainOn hr D W V) :=
    (continuousOn_fieldAverage_layerAvgDomain hi hb hb1 hb2).comp
      (SupportField.continuous_extend V.background).continuousOn fun _ hU ↦ hU
  exact hc.preimage_isClosed_of_isClosed hA (isClosed_singleton (x := V i b.1 b.2))

/-- `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is closed. -/
theorem isClosed_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S) :
    IsClosed (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V) := by
  rw [constraintSet, Set.inter_assoc, Set.inter_comm (fieldsWithData _ _ _ _)]
  exact (isClosed_regularFields D W hG α).inter (isClosed_avgDomainOn_inter_fieldsWithData V)

/-- `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is compact. -/
theorem isCompact_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S) :
    IsCompact (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V) :=
  (isClosed_constraintSet_inter hG α V).isCompact

/-- The action attains its minimum on `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` when this set is nonempty. -/
theorem exists_isMinOn_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hne : (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V).Nonempty) :
    ∃ U ∈ constraintSet hr D W hG α V ∩ avgDomainOn hr D W V,
      IsMinOn SupportField.action (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V) U :=
  (isCompact_constraintSet_inter hG α V).exists_isMinOn hne
    SupportField.continuous_action.continuousOn

/-- A minimal field exists (Core, `def:minimal`(ii)) when the constraint set `𝔘_W(α) ∩ 𝔙_W(V)`
is nonempty and lies in the domain `𝒪_W` of the averages read by the constraints.  The
nonemptiness for regular data is `thm:minimiser`(i) (`CoreLean.WilsonLoop.MinimiserExists`). -/
theorem exists_isMinimal_of_nonempty (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hsub : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V)
    (hne : (constraintSet hr D W hG α V).Nonempty) :
    ∃ U, IsMinimal hr D W hG α V U := by
  rw [← Set.inter_eq_left.2 hsub] at hne
  obtain ⟨U, hU, hmin⟩ := exists_isMinOn_constraintSet_inter hG α V hne
  rw [Set.inter_eq_left.2 hsub] at hU hmin
  exact ⟨U, hU, hmin⟩

/-- The minimal fields of a constraint set inside `𝒪_W` form a compact set. -/
theorem isCompact_setOf_isMinimal (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hsub : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V) :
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
