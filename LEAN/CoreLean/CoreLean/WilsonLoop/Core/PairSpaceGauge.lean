module

public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Core.PairSpace
public import CoreLean.WilsonLoop.Sanity.Gauge

/-!
# Gauge covariance of the conditions of the space of pairs

The set `𝔘^c_j(X; α₀, α₁, γ₀)` of `def:pair-space` is invariant under the gauge transformations
with values in `G` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the remark after
`def:pair-space`): such a transformation `w` carries the real part `U` of a representative to
`U^w`, the form `A'` to `Ad_w A'`, and the forms `K`, `ψ`, `p` of the second entry to their
transforms, with the same norms and moduli, by the covariance of the differences
(`lem:covariance`) and since `Ad_w` is an isometry of the operator norm.  This file proves the
covariance of each ingredient of the conditions (i)–(iii), and of the conditions themselves.

## Main definitions

* `CoreLean.WilsonLoop.SecondEntryForms.gauge`: the transform `(Ad_u K, Ad_u ψ, Ad_u p)` of the
  forms of a second entry.

## Main statements

* `CoreLean.WilsonLoop.Ad_hol_gauge_sub`: along a path from `x` to `x'`,
  `Ad_{U^u(γ)} Ad_{u(x')} Y - Ad_{u(x)} Z = Ad_{u(x)} (Ad_{U(γ)} Y - Z)`, the covariance of the
  transported differences of the Hölder seminorms.
* `CoreLean.WilsonLoop.plaq_gauge_sub_one`, `CoreLean.WilsonLoop.hs_plaq_gauge_sub_one`: the
  deviation `U^u(∂p) - 1` of a plaquette is `Ad_{u(x)}` of that of `U`, with the same norm for `u`
  with values in `G`.
* `CoreLean.WilsonLoop.HolderBoundOn.gauge`: the local Hölder bound of `eq:holder` is invariant
  under the unitary gauge transformations, with the transported forms.
* `CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.gauge`,
  `CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.gauge`,
  `CoreLean.WilsonLoop.HasDivergenceSize.gauge`: the divergence form `eq:divergence-form` and the
  five numbers of `eq:local-divergence-size` are covariant (`def:local-divergence-form`).
* `CoreLean.WilsonLoop.HasGaugeOn.gauge`: the gauges of the boxes (`eq:pair-space-real`) of a gauge
  transform are `v u⁻¹`, with the same form `A`.
* `CoreLean.WilsonLoop.PairOn.gauge_U_eq_expU_mul`, `plaqDev_extend_gauge_of_subset`,
  `hs_plaq_toConfig_gauge_sub_one`, `norm_AdF1_apply`, `norm_Dfw_AdF1_gauge_of_subset`,
  `HasGaugeOn.extend_gauge`: the ingredients of the conditions on a representative of a transformed
  pair, shared by the conditions of one scale and those of several
  (`Core/ExplicitLayerBounds.lean`).
* `CoreLean.WilsonLoop.PairOn.gauge_of_forall_gauge`: a property of the transforms by the gauge
  transformations with values in `G` holds for those with values in `G` on `X`.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.gauge`, `CoreLean.WilsonLoop.IsPairSpaceRep.gauge`:
  **the representatives of the transformed pair**: `(U^u, Ad_u A')` represents `(𝐔, 𝐉)^u`, with
  the same constants.
* `CoreLean.WilsonLoop.IsPairSpaceRep.exists_gauge`: the same for a complex gauge transformation
  `u` with values in `G` at the sites of `X` only.

## Implementation notes

* The covariance lemmas of the ingredients are stated for a gauge transformation with values in
  `GL(N, ℂ)` and the local hypothesis which the proof uses (unitarity or values in `G` at the
  sites which enter), so that a transformation with values in `G` on `X` only is covered.
* The real part of a representative is a field on the bonds of `X`, continued by `1`; the
  continuation of `U^u` agrees with `(U continued by 1)^u` on the bonds of `X` only
  (`SupportField.eqOnBondsIn_extend_gauge`).  The Hölder seminorms read the transports along the
  shortest paths of their pairs, which run in `X` when `4 a_j` is less than the side of the torus
  (`HolderBoundOn.congr`); this is where the Core's `j ∈ [k]` enters
  (`IsPairSpaceRep.gauge`).

## References

* Core `def:pair-space` and the remark after it, `def:local-divergence-form`, `eq:holder`,
  `lem:covariance`, `lem:norms`(ii), (iii).
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Transports LatticePaths

variable [NeZero n]

/-! ### Transports and plaquettes of a gauge transform -/

omit [NeZero n] in
/-- A path from `x` to `y` is a path from `x` in the sense of upstream's `Transports.IsPath` which
ends at `y`. -/
theorem isPathFromTo_iff_isPath_pend {x y : Site n} {γ : List (Bond n)} :
    IsPathFromTo x γ y ↔ IsPath x γ ∧ pend x γ = y := by
  induction γ generalizing x with
  | nil => simp [IsPath, pend]
  | cons b γ ih => simp [IsPath, pend, ih, and_assoc]

omit [NeZero n] in
/-- A shortest path from `x` to `x'` is a path from `x` to `x'`. -/
theorem _root_.CoreLean.Transports.IsShortest.isPathFromTo {x x' : Site n} {γ : List (Bond n)}
    (h : IsShortest x x' γ) : IsPathFromTo x γ x' :=
  isPathFromTo_iff_isPath_pend.2 ⟨h.1, h.2.1⟩

/-- **The covariance of a transported difference** (Core, `eq:holder`, `lem:covariance`): along a
path `γ` from `x` to `x'`,
`Ad_{U^u(γ)} Ad_{u(x')} Y - Ad_{u(x)} Z = Ad_{u(x)} (Ad_{U(γ)} Y - Z)`. -/
theorem Ad_hol_gauge_sub {x x' : Site n} {γ : List (Bond n)} (h : IsPathFromTo x γ x')
    (U : Config N n) (u : Site n → GLN) (Y Z : Mat) :
    Ad ((U.gauge u).hol γ) (Ad (u x') Y) - Ad (u x) Z = Ad (u x) (Ad (U.hol γ) Y - Z) := by
  rw [hol_gauge U u h, Ad_gauge, Ad_sub]

/-- **The deviation of a plaquette of a gauge transform** (Core, `lem:action`(ii)):
`U^u(∂p_{μν}(x)) - 1 = Ad_{u(x)} (U(∂p_{μν}(x)) - 1)`. -/
theorem plaq_gauge_sub_one (U : Config N n) (u : Site n → GLN) (μ ν : Fin 4) (x : Site n) :
    ((plaq (U.gauge u) μ ν x : GLN) : Mat) - 1 = Ad (u x) (((plaq U μ ν x : GLN) : Mat) - 1) := by
  rw [plaq_gauge, Ad_sub]
  simp [Ad]

/-- **The plaquettes of a gauge transform have the same deviation** (Core, `lem:norms`(ii)), for
a gauge transformation with a value in `G` at the base site of the plaquette. -/
theorem hs_plaq_gauge_sub_one {G : GaugeGroup N} {u : Site n → GLN} {x : Site n}
    (hu : u x ∈ G.carrier) (U : Config N n) (μ ν : Fin 4) :
    hs (((plaq (U.gauge u) μ ν x : GLN) : Mat) - 1) = hs (((plaq U μ ν x : GLN) : Mat) - 1) := by
  rw [plaq_gauge_sub_one, G.hs_Ad hu]

/-! ### The Hölder seminorm -/

/-- **The local Hölder bound is gauge invariant** (Core, `eq:holder`, `def:local-divergence-form`;
`lem:covariance`): a Hölder bound of `f` with the transports of `U` is a Hölder bound of `Ad_u f`
with the transports of `U^u`, with the same constant, for a gauge transformation which is unitary
at the first sites `T` of the pairs. -/
theorem HolderBoundOn.gauge {U : Config N n} {X T : Finset (Site n)} {s : ℕ} {ι : Type*}
    {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β : ℝ} {u : Site n → GLN}
    (hu : ∀ x ∈ T, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (h : HolderBoundOn U X T s cell f c β) :
    HolderBoundOn (U.gauge u) X T s cell (fun i ↦ AdF0 u (f i)) c β :=
  fun i x x' γ hx hx' hγ h0 hs hX ↦ by
    simp only [AdF0]
    rw [Ad_hol_gauge_sub hγ.isPathFromTo, SupportCont.opNorm_Ad_unitary (hu x hx)]
    exact h i x x' γ hx hx' hγ h0 hs hX

/-! ### The forms of a second entry -/

namespace SecondEntryForms

section Gauge

omit [NeZero n]

/-- **The transform of the forms of a second entry** by a gauge transformation `u` (Core, the
remark after `def:pair-space`): `(Ad_u K, Ad_u ψ, Ad_u p)`. -/
def gauge (u : Site n → GLN) (F : SecondEntryForms N n) : SecondEntryForms N n :=
  ⟨AdF2 u F.K, AdF0 u F.ψ, AdF1 u F.p⟩

variable (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (F : SecondEntryForms N n)

@[simp]
theorem gauge_K : (F.gauge u).K = AdF2 u F.K :=
  rfl

@[simp]
theorem gauge_ψ : (F.gauge u).ψ = AdF0 u F.ψ :=
  rfl

@[simp]
theorem gauge_p : (F.gauge u).p = AdF1 u F.p :=
  rfl

@[simp]
theorem gauge_one : F.gauge 1 = F := by
  ext <;> simp [AdF0, AdF1, AdF2]

theorem gauge_gauge (v : Site n → GLN) : (F.gauge u).gauge v = F.gauge (v * u) := by
  ext <;> simp [AdF0, AdF1, AdF2, Ad_mul]

end Gauge

/-- **The divergence form is covariant** (Core, `eq:divergence-form`, `lem:covariance`): forms of
a second entry `𝐉` with respect to `U` transform to forms of `Ad_u 𝐉` with respect to `U^u`, for a
gauge transformation with values in `G` at the sites of `X`. -/
theorem IsFormOf.gauge {F : SecondEntryForms N n} {u : Site n → GLN} {G : GaugeGroup N}
    {a : ℂ} {U : Config N n} {X : Finset (Site n)} {J : bondsIn X → Mat}
    (h : F.IsFormOf G a U X J) (hu : ∀ x ∈ X, u x ∈ G.carrier) :
    (F.gauge u).IsFormOf G a (U.gauge u) X fun b ↦ Ad (u b.1.2) (J b) where
  K_mem x μ ν hp := GaugeGroup.Ad_mem_lieC_of_mem (hu x (plaqCorners_subset_iff.1 hp).1)
    (h.K_mem x μ ν hp)
  K_antisymm x μ ν hp := by simp [AdF2, h.K_antisymm x μ ν hp, Ad_neg]
  ψ_mem x hx := GaugeGroup.Ad_mem_lieC_of_mem (hu x hx) (h.ψ_mem x hx)
  p_mem b hb := GaugeGroup.Ad_mem_lieC_of_mem
    (hu _ (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1) (h.p_mem b hb)
  eq b hb := by
    rw [h.eq b hb, gauge_K, gauge_ψ, gauge_p, Ds2_gauge, D0_gauge]
    simp only [AdF1, Ad_add]

/-- **The five numbers of `eq:local-divergence-size` are gauge invariant** (Core, the remark after
`def:pair-space`): the transformed forms are of the same size with respect to `U^u`, for a gauge
transformation which is unitary at the sites of `T`. -/
theorem IsOfSizeOn.gauge {S : Scales} {F : SecondEntryForms N S.size} {U : Config N S.size}
    {X T : Finset (Site S.size)} {j : ℕ} {β γ : ℝ} {u : Site S.size → GLN}
    (h : F.IsOfSizeOn U X T j β γ) (hu : ∀ x ∈ T, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    (F.gauge u).IsOfSizeOn (U.gauge u) X T j β γ where
  K_le x hx μ ν hp := by
    rw [gauge_K, AdF2, SupportCont.opNorm_Ad_unitary (hu x hx)]
    exact h.K_le x hx μ ν hp
  K_holder := h.K_holder.gauge hu
  ψ_le x hx hX := by
    rw [gauge_ψ, AdF0, SupportCont.opNorm_Ad_unitary (hu x hx)]
    exact h.ψ_le x hx hX
  ψ_holder := h.ψ_holder.gauge hu
  p_le b hb hT := by
    rw [gauge_p, AdF1, SupportCont.opNorm_Ad_unitary (hu _ hT)]
    exact h.p_le b hb hT

end SecondEntryForms

/-- **The size of a second entry is gauge invariant** (Core, `def:local-divergence-form` and the
remark after `def:pair-space`): if `𝐉` is of the size `γ` at the scale `j` on `X` with respect to
`U`, then `Ad_u 𝐉` is of the size `γ` with respect to `U^u`, with the transformed forms, for a
gauge transformation with values in `G` at the sites of `X`. -/
theorem HasDivergenceSize.gauge {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
    {X : Finset (Site S.size)} {j : ℕ} {β γ : ℝ} {J : bondsIn X → Mat}
    (h : HasDivergenceSize G S U X j β γ J) {u : Site S.size → GLN}
    (hu : ∀ x ∈ X, u x ∈ G.carrier) :
    HasDivergenceSize G S (U.gauge u) X j β γ fun b ↦ Ad (u b.1.2) (J b) :=
  let ⟨F, hF, hs⟩ := h
  ⟨F.gauge u, hF.gauge hu, hs.gauge fun x hx ↦ G.unitary _ (hu x hx)⟩

/-! ### The gauges of the boxes -/

/-- **The gauges of the boxes of a gauge transform** (Core, `def:pair-space`(i),
`eq:pair-space-real`): if the lift of `U` has the gauge `v` on the set `D` of the covering space,
`U^v = e^{i a A}`, then the lift of `U^u` has the gauge `v u⁻¹` with the same form `A`, for a gauge
transformation `u` with values in `G` at the images of the sites of `D`. -/
theorem HasGaugeOn.gauge {G : GaugeGroup N} {a s r : ℝ} {U : Config N n} {D : Set (Fin 4 → ℤ)}
    (h : HasGaugeOn G a U D s r) {u : Site n → GLN} (hu : ∀ z ∈ D, u (ofs 0 z) ∈ G.carrier) :
    HasGaugeOn G a (U.gauge u) D s r := by
  classical
  obtain ⟨v, A, h₁, h₂⟩ := h
  refine ⟨fun z ↦ if hz : z ∈ D then v z * ⟨(u (ofs 0 z))⁻¹, G.carrier.inv_mem (hu z hz)⟩
    else v z, A, fun μ z hz hz' ↦ ?_, h₂⟩
  obtain ⟨hA, heq, hle⟩ := h₁ μ z hz hz'
  refine ⟨hA, ?_, hle⟩
  rw [← heq]
  simp only [hz, hz', ↓reduceDIte, Config.gauge, ← ofs_add_single_one, Subgroup.coe_mul,
    _root_.mul_inv_rev]
  group

/-! ### The configurations of the transforms -/

/-- The transform of a pair is read at the values of the gauge transformation at the sites of
`X` only. -/
theorem PairOn.gauge_congr {X : Finset (Site n)} {u u' : Site n → GLN}
    (h : ∀ x ∈ X, u x = u' x) (q : PairOn N X) : q.gauge u = q.gauge u' := by
  ext b : 2
  · obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 b.2
    simp only [PairOn.gauge_U, h _ hx, h _ hxμ]
  · simp only [PairOn.gauge_J, h _ (mem_bondsIn.1 b.2).1]

/-- **The configuration of the transform of a pair is the transform of its configuration** on the
bonds of `X`. -/
theorem PairOn.eqOnBondsIn_toConfig_gauge {X : Finset (Site n)} (q : PairOn N X)
    (u : Site n → GLN) : EqOnBondsIn X (q.gauge u).toConfig (q.toConfig.gauge u) :=
  fun b hb ↦ by
    rw [PairOn.toConfig_of_mem _ hb, PairOn.gauge_U, Config.gauge, PairOn.toConfig_of_mem _ hb]

/-- **The continuation of the transform of a field on `X` is the transform of its continuation**
on the bonds of `X`: both continue by `1`. -/
theorem SupportField.eqOnBondsIn_extend_gauge {G : GaugeGroup N} {X : Finset (Site n)}
    (U : SupportField G X) (u : Site n → G.carrier) :
    EqOnBondsIn X ((U.gauge u).extend 1).toConfig
      ((U.extend 1).toConfig.gauge fun x ↦ (u x : GLN)) := by
  rw [← GField.toConfig_gauge, ← SupportField.extend_gauge]
  exact SupportField.eqOnBondsIn_extend _ _ _

/-! ### The ingredients of the representatives of a transformed pair -/

section Ingredients

variable {G : GaugeGroup N} {X : Finset (Site n)} {q : PairOn N X} {U : SupportField G X}
  {A' : Form1 N n} (u : Site n → G.carrier)

/-- **The real part and the form of a transformed pair** (Core, the remark after `def:pair-space`):
if `𝐔 = e^{cA'} U` at a bond, then `𝐔^u = e^{c Ad_u A'} U^u` there, for any scalar `c` (the pair
space has `c = ia`). -/
theorem PairOn.gauge_U_eq_expU_mul {c : ℂ} {b : bondsIn X}
    (h : q.U b = expU (c • A' b.1.1 b.1.2) * (U b : GLN)) :
    (q.gauge fun x ↦ (u x : GLN)).U b =
      expU (c • AdF1 (fun x ↦ (u x : GLN)) A' b.1.1 b.1.2) * ((U.gauge u) b : GLN) := by
  rw [PairOn.gauge_U, h, AdF1, ← Ad_smul, ← expU_conj]
  simp only [SupportField.gauge, Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- **The plaquettes of the real part of a transform** on the plaquettes of `X` (Core
`lem:norms`(ii)): the continuation of `U^u` by `1` has the deviations of that of `U`. -/
theorem plaqDev_extend_gauge_of_subset {p : Site n × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ X) :
    plaqDev ((U.gauge u).extend 1) p = plaqDev (U.extend 1) p := by
  rw [plaqDev_congr ((SupportField.eqOnBondsIn_extend 1 (GField.gauge 1 u) _).mono hp),
    SupportField.extend_gauge, plaqDev_gauge]

/-- **The plaquettes of a transformed pair** on the plaquettes of `X` (Core `lem:norms`(ii)). -/
theorem hs_plaq_toConfig_gauge_sub_one {p : Site n × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ X) :
    hs (((plaq (q.gauge fun x ↦ (u x : GLN)).toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) =
      hs (((plaq q.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) := by
  rw [plaq_congr_of_bondsIn (PairOn.eqOnBondsIn_toConfig_gauge q _) hp,
    hs_plaq_gauge_sub_one (u p.1).2]

omit [NeZero n] in
/-- **The transformed form has the norms of the form** (Core `lem:norms`(iii)). -/
theorem norm_AdF1_apply (μ : Fin 4) (x : Site n) :
    ‖AdF1 (fun x ↦ (u x : GLN)) A' μ x‖ = ‖A' μ x‖ := by
  rw [AdF1, G.opNorm_Ad (u _).2]

/-- **The first differences of the transformed form** with the transports of the transformed real
part, on the plaquettes of `X`, have the norms of those of the form (Core `lem:covariance`,
`lem:norms`(iii)). -/
theorem norm_Dfw_AdF1_gauge_of_subset (a : ℂ) {x : Site n} {μ ν : Fin 4}
    (hp : plaqCorners x μ ν ⊆ X) :
    ‖Dfw a ((U.gauge u).extend 1).toConfig μ (AdF1 (fun x ↦ (u x : GLN)) A' ν) x‖ =
      ‖Dfw a (U.extend 1).toConfig μ (A' ν) x‖ := by
  obtain ⟨hx, hxμ, -, -⟩ := plaqCorners_subset_iff.1 hp
  rw [Dfw_congr _ (SupportField.eqOnBondsIn_extend_gauge U u) _ _ hx hxμ,
    show AdF1 (fun x ↦ (u x : GLN)) A' ν = AdF0 (fun x ↦ (u x : GLN)) (A' ν) from rfl,
    Dfw_gauge, AdF0, G.opNorm_Ad (u x).2]

/-- **The gauges of the boxes of the real part of a transform**, on a set of the covering space
whose sites lie in `X` (`HasGaugeOn.gauge`). -/
theorem HasGaugeOn.extend_gauge {a s r : ℝ} {D : Set (Fin 4 → ℤ)} (hD : ∀ z ∈ D, ofs 0 z ∈ X)
    (h : HasGaugeOn G a (U.extend 1).toConfig D s r) :
    HasGaugeOn G a ((U.gauge u).extend 1).toConfig D s r :=
  (h.gauge fun _ _ ↦ (u _).2).congr_of_subset (SupportField.eqOnBondsIn_extend_gauge U u).symm hD

/-- **A property of the transforms by the gauge transformations with values in `G` holds for the
transform by a transformation with values in `G` on `X`**: the values off `X` do not enter
(`PairOn.gauge_congr`). -/
theorem PairOn.gauge_of_forall_gauge {P : PairOn N X → Prop}
    (h : ∀ w : Site n → G.carrier, P (q.gauge fun x ↦ (w x : GLN))) {u : Site n → GLN}
    (hu : ∀ x ∈ X, u x ∈ G.carrier) : P (q.gauge u) := by
  classical
  let w : Site n → G.carrier := fun x ↦ if hx : x ∈ X then ⟨u x, hu x hx⟩ else 1
  rw [PairOn.gauge_congr (u' := fun x ↦ (w x : GLN)) (fun x hx ↦ by simp [w, hx]) q]
  exact h w

end Ingredients

section FieldSize

variable {S : Scales} {G : GaugeGroup N} {X T : Finset (Site S.size)}

/-- A unitary change of gauge preserves both bounds of (E3) on the bonds and plaquettes of
`X` based in `T` (Core `def:evaluation-pairs`, `lem:covariance`, `lem:norms`(iii)). -/
theorem IsFieldOfSizeOn.gauge {U : SupportField G X} {j : ℕ} {ρ : ℝ} {A : Form1 N S.size}
    (h : IsFieldOfSizeOn S (U.extend 1).toConfig X T j ρ A) (u : Site S.size → G.carrier) :
    IsFieldOfSizeOn S ((U.gauge u).extend 1).toConfig X T j ρ (AdF1 (fun x ↦ (u x : GLN)) A) where
  A_le b hb hx := by rw [norm_AdF1_apply]; exact h.A_le b hb hx
  grad_le x hx μ ν hp := by
    rw [norm_Dfw_AdF1_gauge_of_subset u _ hp]
    exact h.grad_le x hx μ ν hp

/-- **The size of a field is invariant under the gauge transformations with values in `G`** (Core
`lem:covariance`, `lem:norms`(iii)), with the transports of the transformed gauge field. -/
theorem IsFieldOfSize.gauge {U : SupportField G X} {j : ℕ} {ρ : ℝ} {A : Form1 N S.size}
    (h : IsFieldOfSize S (U.extend 1).toConfig X j ρ A) (u : Site S.size → G.carrier) :
    IsFieldOfSize S ((U.gauge u).extend 1).toConfig X j ρ (AdF1 (fun x ↦ (u x : GLN)) A) :=
  isFieldOfSizeOn_self_iff.1 ((isFieldOfSizeOn_self_iff.2 h).gauge u)

end FieldSize

/-! ### The representatives of a transformed pair -/

section Representatives

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ} {j : ℕ} {X : Finset (Site C.size)}
  {α₀ α₁ γ₀ : ℝ} {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}

/-- The field bounds of Core `def:pair-space`(i),(ii) give the size at scale `j` on `X`. -/
theorem IsPairSpaceConfigRep.isFieldOfSize (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') :
    IsFieldOfSize C.toScales (U.extend 1).toConfig X j α₁ A' :=
  ⟨h.form_le, h.grad_le⟩

/-- **The conditions on the configuration are gauge covariant** (Core, the remark after
`def:pair-space`, for the conditions (i), (ii) and the plaquettes of (iii)): if `(U, A')` is a
representative of `q`, then `(U^u, Ad_u A')` is a representative of `q^u` with the same constants,
for a gauge transformation with values in `G`.  The plaquettes are conjugated
(`lem:norms`(ii)), the gauges of the boxes become `v u⁻¹` (`HasGaugeOn.gauge`), and `Ad_u` is an
isometry commuting with the covariant differences (`lem:covariance`, `lem:norms`(iii)). -/
theorem IsPairSpaceConfigRep.gauge (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    (u : Site C.size → G.carrier) :
    IsPairSpaceConfigRep C G Br j α₀ α₁ (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)
      (AdF1 (fun x ↦ (u x : GLN)) A') where
  eq b := PairOn.gauge_U_eq_expU_mul u (h.eq b)
  plaq_le x μ ν hμν hp := by
    rw [plaqDev_extend_gauge_of_subset (p := (x, μ, ν)) u hp]; exact h.plaq_le x μ ν hμν hp
  box B hB hs hX := (h.box B hB hs hX).extend_gauge u hX
  form_mem b hb := GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h.form_mem b hb)
  form_le := (h.isFieldOfSize.gauge u).A_le
  grad_le := (h.isFieldOfSize.gauge u).grad_le
  plaq_pair_le x μ ν hμν hp := by
    rw [hs_plaq_toConfig_gauge_sub_one (p := (x, μ, ν)) u hp]; exact h.plaq_pair_le x μ ν hμν hp

/-- **The conditions (i)–(iii) are gauge covariant** (Core, the remark after `def:pair-space`): if
`(U, A')` is a representative of `q` satisfying (i)–(iii), then `(U^u, Ad_u A')` is one of `q^u`,
with the transformed forms of the second entry, for a gauge transformation with values in `G` and
a scale `j ≤ k` (`def:pair-space`: `j ∈ [k]`).  The scale enters through the Hölder seminorms of
the second entry: the transports of `U^u` continued by `1` are those of `(U continued by 1)^u`
along the shortest paths of the pairs, which run in `X` for `j ≤ k`. -/
theorem IsPairSpaceRep.gauge (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A') (hj : j ≤ C.k)
    (u : Site C.size → G.carrier) :
    IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)
      (AdF1 (fun x ↦ (u x : GLN)) A') where
  toIsPairSpaceConfigRep := h.toIsPairSpaceConfigRep.gauge u
  J_mem b := GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h.J_mem b)
  size := (h.size.gauge fun x _ ↦ (u x).2).congr
    (SupportField.eqOnBondsIn_extend_gauge U u).symm hj

/-- **The transform of a pair by a gauge transformation with values in `G` on `X` has a
representative** satisfying (i)–(iii) (Core, the remark after `def:pair-space`): the values of the
transformation off `X` do not enter (`PairOn.gauge_congr`), and on `X` it is the transformation
of `IsPairSpaceRep.gauge`. -/
theorem IsPairSpaceRep.exists_gauge (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A')
    (hj : j ≤ C.k) {u : Site C.size → GLN} (hu : ∀ x ∈ X, u x ∈ G.carrier) :
    ∃ (U' : SupportField G X) (A'' : Form1 N C.size),
      IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ (q.gauge u) U' A'' :=
  PairOn.gauge_of_forall_gauge
    (P := fun q' ↦ ∃ U' A'', IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q' U' A'')
    (fun w ↦ ⟨_, _, h.gauge hj w⟩) hu

end Representatives

end WilsonLoop

end CoreLean
