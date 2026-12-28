module

public import CoreLean.WilsonLoop.Core.ComplexMove
public import CoreLean.WilsonLoop.Core.DomainComplexAverages
public import CoreLean.WilsonLoop.Core.PairExtension
public import CoreLean.WilsonLoop.Core.PairSpaceBridge

/-!
# The averages of a pair on the layers of a sequence — `lem:real-point`, `def:evaluation-pairs`

Let `𝐔 = e^{ia₀A'}U` be the configuration of a pair with the explicit conditions (E1) and (E3) of
`def:evaluation-pairs` for a sequence of domains: on the layer `m` the plaquettes of `U` are at most
`α (a₀/a_m)²` and `a_m‖A'‖ ≤ τ`.  Then on the layer `i` of the sequence, and of every sequence with
smaller domains, such as a localisation of it, the averages `M^i(U)` are regular and
`M^i(𝐔) = e^{iB}M^i(U)` with `‖B‖ ≤ Kτ`.  This is the computation of the proof of `lem:real-point`,
which the proof of `lem:wilson-configurations` uses on all the layers.  There both sides are read
for two pairs with the same gauge field `U`.

The blocks of a bond of the layer `i` lie in `Ω_{i-1}` (`lem:layer-bonds`), where the form is only
bounded by `τ/a_{i-1}`.  So the constant `K` contains a factor `L`, and the bound of the plaquettes
a factor `L²`.

The pair reads `U` on the bonds of `X` only, and so do the averages of the blocks in `X`.  They are
taken of any gauge field `U₀` of the torus which is `U` on these bonds, such as `U.extend 1`
(`SupportField.restrict_extend`) or a background of which `U` is the restriction.

## Main definitions

* `CoreLean.WilsonLoop.IsLayerPairOver`: a pair over a gauge field, with bounds of its plaquettes
  and of its form.

## Main statements

* `CoreLean.WilsonLoop.exists_isLayerPairOver_of_mem_layerPairSpace`: a pair of the space
  `𝔘̃^c_j(X; α̃₀, α̃₁)` is a pair over a gauge field.
* `CoreLean.WilsonLoop.exists_isMoveOn_fieldAverage_bondCells`: `M^n(e^{ia₀A}U)` is a move of
  `M^n(U)`, for a form and plaquettes which are small on the blocks of the bonds.
* `CoreLean.WilsonLoop.DomainSeq.plaqDev_le_of_forall_mem_layerOf`,
  `CoreLean.WilsonLoop.DomainSeq.isRegularData_averages_of_mem_Ω`,
  `CoreLean.WilsonLoop.DomainSeq.exists_complexAverages_eq_averages_of_mem_Ω`: a gauge field with
  bounds of the plaquettes on the layers has these bounds on the domains, and its averages are
  regular data and are the holomorphic averages.
* `CoreLean.WilsonLoop.IsLayerPairRep.exists_isMoveOn_averages`: the averages of a pair on the
  layers.
* `CoreLean.WilsonLoop.IsLayerPairRep.isRegularData_averages`: the averages of its gauge field are
  regular data.
* `CoreLean.WilsonLoop.IsLayerPairRep.plaqSmallOn_averages`: their plaquettes in the last domain.

## References

* Core, `def:evaluation-pairs`, `def:pair-space-layers`, `lem:real-point`,
  `prop:relative-average-order`(vi),
  `prop:regular-averages`(ii), `lem:layer-bonds`, `lem:two-minimisers`(i),
  `lem:wilson-configurations`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

/-- `m_𝕋 ≥ 2`, by `M ≥ L² M₂`. -/
theorem CubeSystem.two_le_mT (C : CubeSystem) : 2 ≤ C.mT := by
  have := C.eM₂_add_two_le
  have := C.eM_le_mT
  omega

variable {N : ℕ} {G : GaugeGroup N}

/-- **A pair over the gauge field `U`** (Core, `def:evaluation-pairs`): the pair `q` on `X` has a
representation with the real part `U` and the explicit conditions of `𝔈_n(X; ·)` for the domains
`Ω`, for some bounds, of which those of the plaquettes are at most `α_m` and those of the form at
most `τ_m` in the layers `m ≤ n`. -/
def IsLayerPairOver (C : CubeSystem) (G : GaugeGroup N) (Ω : ℕ → Finset (Site C.size)) (n : ℕ)
    (α τ : ℕ → ℝ) {X : Finset (Site C.size)} (U : SupportField G X) (q : PairOn N X) : Prop :=
  ∃ (βd Br : ℝ) (bd : LayerBounds) (A' : Form1 N C.size) (F : SecondEntryForms N C.size),
    IsLayerPairRep C G βd Br Ω n bd q U A' F ∧ (∀ m ≤ n, bd.plaq m ≤ α m) ∧
      ∀ m ≤ n, bd.form m ≤ τ m

/-- **The gauge field of a representation** (Core, `def:evaluation-pairs`): a pair with a
representation with the real part `U` and the bounds `bd` is a pair over `U`, with these bounds. -/
theorem IsLayerPairRep.isLayerPairOver {C : CubeSystem} {Ω : ℕ → Finset (Site C.size)} {n : ℕ}
    {βd Br : ℝ} {bd : LayerBounds} {X : Finset (Site C.size)} {U : SupportField G X}
    {q : PairOn N X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G βd Br Ω n bd q U A' F) :
    IsLayerPairOver C G Ω n bd.plaq bd.form U q :=
  ⟨βd, Br, bd, A', F, h, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- **A pair of the space of several scales lies over a gauge field** (Core,
`def:pair-space-layers`), with the bounds `c_{j,m} α_{0,m}` of its plaquettes and `c_{j,m} α_{1,m}`
of its form. -/
theorem exists_isLayerPairOver_of_mem_layerPairSpace [NeZero N] {C : CubeSystem}
    {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)}
    {α₀ α₁ : ℕ → ℝ} {q : PairOn N X} (hq : q ∈ layerPairSpace P Ω j X α₀ α₁) :
    ∃ U : SupportField G X, IsLayerPairOver C G Ω j (fun m ↦ layerFactor P.β j m * α₀ m)
      (fun m ↦ layerFactor P.β j m * α₁ m) U q := by
  obtain ⟨U, A', F, h⟩ := hq
  exact ⟨U, h.isLayerPairOver⟩

/-- Larger bounds of the plaquettes and of the form. -/
theorem IsLayerPairOver.mono {C : CubeSystem} {Ω : ℕ → Finset (Site C.size)} {n : ℕ}
    {α τ α' τ' : ℕ → ℝ} {X : Finset (Site C.size)} {U : SupportField G X} {q : PairOn N X}
    (h : IsLayerPairOver C G Ω n α τ U q) (hα : ∀ m ≤ n, α m ≤ α' m) (hτ : ∀ m ≤ n, τ m ≤ τ' m) :
    IsLayerPairOver C G Ω n α' τ' U q := by
  obtain ⟨βd, Br, bd, A', F, hq, hbα, hbτ⟩ := h
  exact ⟨βd, Br, bd, A', F, hq, fun m hm ↦ (hbα m hm).trans (hα m hm),
    fun m hm ↦ (hbτ m hm).trans (hτ m hm)⟩

/-- **The averages of `e^{ia₀A}U` are a move of those of `U`** (Core,
`prop:relative-average-order`(vi)): there are `c > 0` and `K ≥ 0`, depending on `G`, `r` and `L`,
such that for a gauge field `U` with plaquettes at most `α(a₀/a_n)²`, and a form `A` in `𝔤^c` with
`a_n‖A‖ ≤ t`, both on the blocks of the bonds of a set `T` of bonds of `T^{(n)}`, `α, t ≤ c`, the
averages on `T` are `M^n(e^{ia₀A}U) = e^{iB}M^n(U)` with `B` in `𝔤^c` and `‖B‖ ≤ Kt`. -/
theorem exists_isMoveOn_fieldAverage_bondCells [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {n : ℕ} {hn : n ≤ S.k}
      {U : GField G S.size} {A : Form1 N S.size} {T : Finset (Fin 4 × Site (S.cellNum n))}
      {α t : ℝ}, 0 ≤ α → α ≤ c → t ≤ c → (∀ b ∈ T, S.PlaqLeOnBlocks hn b U α) →
      (∀ b ∈ T, ∀ d ∈ bondsIn (S.bondCells hn b),
        A d.1 d.2 ∈ G.lieC ∧ S.spacing n * ‖A d.1 d.2‖ ≤ t) →
      G.IsMoveOn T (fieldAverage S hr n hn U).toConfig (K * t)
        (S.complexAverage n hn (moveC U.toConfig ((S.spacing 0 : ℂ) • A))) := by
  by_cases hL : ∃ S : Scales, S.L = L
  swap
  · exact ⟨1, 0, one_pos, le_rfl, fun {S} hS ↦ absurd ⟨S, hS⟩ hL⟩
  obtain ⟨S₀, rfl⟩ := hL
  have hh : 1 ≤ S₀.blockRadius := by
    have := S₀.three_le_L
    have := S₀.L_eq_two_mul_blockRadius_add_one
    omega
  obtain ⟨c₁, hc₁, K, hK, H₁⟩ := exists_isAverageExponent G.isClosed_mats hh
  obtain ⟨c₂, hc₂, H₂⟩ := exists_fieldAverage_eq_complexAverage hr hh
  refine ⟨min c₁ c₂, K, lt_min hc₁ hc₂, hK, ?_⟩
  intro S hSL hmT n hn U A T α t hα hαc htc hU hA b hb
  have hS : S.blockRadius = S₀.blockRadius := by unfold Scales.blockRadius; rw [hSL]
  have key := H₁ hS hmT hα (hαc.trans (min_le_left _ _)) (htc.trans (min_le_left _ _)) (hU b hb)
    (X := (S.spacing 0 : ℂ) • A) (fun d hd ↦ (G.lieCSubmodule hG).smul_mem _ (hA b hb d hd).1)
    (Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦
      (hA b hb (ν, x) (mem_bondsIn.2 ⟨hx, hx'⟩)).2)
  refine ⟨_, key.mem_lieC, key.norm_le, ?_⟩
  rw [key.complexAverage_eq]
  exact congrArg _ (H₂ hS hα (hαc.trans (min_le_right _ _)) (hU b hb)).symm

section Domain

variable {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (D : DomainSeq C.toScales e he R) {n : ℕ}
  {X : Finset (Site C.size)} {V : GField G C.size} {α : ℝ}

/-- **Bounds of the plaquettes on the layers give bounds on the domains** (Core,
`def:evaluation-pairs`(E1)): if the plaquettes in `X` based in the layer `m` are at most
`β_m(a₀/a_m)²`, `β_m ≤ α`, then those in `X ∩ Ω_i` are at most `α(a₀/a_i)²`. -/
theorem DomainSeq.plaqDev_le_of_forall_mem_layerOf {β : ℕ → ℝ} (hα₀ : 0 ≤ α)
    (hα : ∀ m ≤ n, β m ≤ α)
    (h : ∀ m ≤ n, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → x ∈ layerOf D.Ω n X m →
      (plaqDev V (x, μ, ν) : ℝ) ≤ β m * (C.spacing 0 / C.spacing m) ^ 2) {i : ℕ} (hi : i ≤ n) :
    ∀ p ∈ plaquettesIn (X ∩ D.Ω i),
      (plaqDev V p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2 := by
  rintro ⟨x, μ, ν⟩ hp
  obtain ⟨hlt, hp⟩ := mem_plaquettesIn.1 hp
  have hx := mem_inter.1 (hp (mem_plaqCorners_self x μ ν))
  obtain ⟨m, him, hmn, hxm⟩ := D.exists_mem_layerOf hi hx.1 hx.2
  have h₀ := C.spacing_pos 0
  have h₁ := C.spacing_pos i
  have h₂ := C.spacing_monotone him
  have h₃ := C.spacing_pos m
  refine (h m hmn x μ ν hlt.ne (hp.trans inter_subset_left) hxm).trans ?_
  gcongr
  exact hα m hmn

variable {D} {e' : ℕ} {he' : e' ≤ C.mT} {R' : ℕ} {D' : DomainSeq C.toScales e' he' R'}

/-- **The plaquettes on the blocks of a bond of a layer** (Core, `lem:layer-bonds`): the blocks of a
bond of the layer `i` of `D'` lie in `Ω_{i-1}`, so that bounds `α(a₀/a_j)²` of the plaquettes in
`X ∩ Ω_j` give the bound `αL²(a₀/a_i)²` on the blocks which lie in `X`. -/
theorem DomainSeq.plaqLeOnBlocks_of_mem_layerBonds (hRM : 2 * C.L ≤ R' * C.L ^ e')
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hn : D.Ω (n + 1) = ∅) (hα₀ : 0 ≤ α)
    (hV : ∀ i ≤ n, ∀ p ∈ plaquettesIn (X ∩ D.Ω i),
      (plaqDev V p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ D'.layerBonds i hi) (hbX : C.bondCells hi b ⊆ X) :
    C.PlaqLeOnBlocks hi b V (α * (C.L : ℝ) ^ 2) :=
  ((DomainSeq.HasSmallPlaquettesOn.of_mem_Ω hn hα₀ hV).mono hΩ Subset.rfl).plaqLeOnBlocks
    hα₀ hRM hi hb hbX

/-- **The averages of a gauge field with bounds of the plaquettes on the domains are regular data**
(Core, `lem:two-minimisers`(i)), on a set `W ⊆ X` with the collar of `D'`, for a sequence `D'` with
domains in those of `D`: with the constant `2L²α`. -/
theorem DomainSeq.isRegularData_averages_of_mem_Ω [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hRM : 2 * C.L ≤ R' * C.L ^ e') (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hn : D.Ω (n + 1) = ∅) {W : Finset (Site C.size)} (hWX : W ⊆ X) (hW : D'.HasCollar W)
    (hα₀ : 0 ≤ α) (hαc : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r C.L)
    (hV : ∀ i ≤ n, ∀ p ∈ plaquettesIn (X ∩ D.Ω i),
      (plaqDev V p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) :
    IsRegularData hr D' W (Data.averages hr V) (2 * ((C.L : ℝ) ^ 2 * α)) :=
  (DomainSeq.HasSmallPlaquettesOn.of_mem_Ω hn hα₀ hV).isRegularData_averages
    hr hRM hΩ hWX hW hα₀ hαc

/-- **The averages of a gauge field with bounds of the plaquettes on the domains are the holomorphic
averages** (Core, `def:average`, `lem:average-domain`(ii)): there is `c > 0`, depending on `G`, `r`
and `L`, such that this holds, if the plaquettes in `X ∩ Ω_i` are at most `α(a₀/a_i)²` with
`αL² ≤ c`, at the bonds of the layers of every sequence `D'` with domains in those of `D`, whose
blocks lie in `X`. -/
theorem DomainSeq.exists_complexAverages_eq_averages_of_mem_Ω [NeZero N] [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {e e' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}
      {R R' : ℕ} {D : DomainSeq C.toScales e he R} {D' : DomainSeq C.toScales e' he' R'},
      2 * C.L ≤ R' * C.L ^ e' → (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ {n : ℕ}, D.Ω (n + 1) = ∅ →
      ∀ {X : Finset (Site C.size)} {V : GField G C.size} {α : ℝ}, 0 ≤ α → α * (C.L : ℝ) ^ 2 ≤ c →
      (∀ i ≤ n, ∀ p ∈ plaquettesIn (X ∩ D.Ω i),
        (plaqDev V p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ D'.layerBonds i hi, C.bondCells hi b ⊆ X →
        C.complexAverages V.toConfig i b.1 b.2 =
          (Data.averages hr V i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨c, hc, H⟩ := DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages hr L
  refine ⟨c, hc, ?_⟩
  intro C hC e e' he he' R R' D D' hRM hΩ n hn X V α hα hαc hV
  exact H hC hRM hα hαc ((DomainSeq.HasSmallPlaquettesOn.of_mem_Ω hn hα hV).mono hΩ Subset.rfl)

end Domain

namespace IsLayerPairRep

variable {C : CubeSystem} {βd Br : ℝ} {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
  {D : DomainSeq C.toScales e he R} {n : ℕ} {bd : LayerBounds} {X : Finset (Site C.size)}
  {q : PairOn N X} {U₀ : GField G C.size} {U : SupportField G X} {A' : Form1 N C.size}
  {F : SecondEntryForms N C.size}

/-- **(E1) on a domain** (Core, `def:evaluation-pairs`): if the bounds of the plaquettes of all the
layers are at most `α`, the plaquettes in `X ∩ Ω_i` of every gauge field `U₀` which is `U` on the
bonds of `X` are at most `α(a₀/a_i)²`. -/
theorem plaqDev_le_of_mem_Ω (h : IsLayerPairRep C G βd Br D.Ω n bd q U A' F)
    (hU : SupportField.restrict X U₀ = U) {α : ℝ} (hα₀ : 0 ≤ α) (hα : ∀ m ≤ n, bd.plaq m ≤ α)
    {i : ℕ} (hi : i ≤ n) :
    ∀ p ∈ plaquettesIn (X ∩ D.Ω i),
      (plaqDev U₀ p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2 := by
  subst hU
  refine D.plaqDev_le_of_forall_mem_layerOf hα₀ hα (fun m hm x μ ν hμν hx hxm ↦ ?_) hi
  have hp : plaqDev ((SupportField.restrict X U₀).extend 1) (x, μ, ν) = plaqDev U₀ (x, μ, ν) :=
    plaqDev_congr ((SupportField.eqOnBondsIn_toConfig_extend_restrict X U₀ 1).mono hx)
  exact hp ▸ h.plaq_le m hm x μ ν hμν hx hxm

/-- **(E1) on a domain for a pair with values in `G`** (Core, `def:evaluation-pairs`): (E1) bounds
the plaquettes of the pair as those of the gauge field of its base. -/
theorem plaqDev_pair_le_of_mem_Ω (h : IsLayerPairRep C G βd Br D.Ω n bd q U A' F)
    {V : GField G C.size} (hV : q.toConfig = V.toConfig) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : ∀ m ≤ n, bd.plaq m ≤ α) {i : ℕ} (hi : i ≤ n) :
    ∀ p ∈ plaquettesIn (X ∩ D.Ω i),
      (plaqDev V p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2 :=
  D.plaqDev_le_of_forall_mem_layerOf hα₀ hα (fun m hm x μ ν hμν hx hxm ↦ by
    rw [coe_plaqDev, ← hV]
    exact h.plaq_pair_le m hm x μ ν hμν hx hxm) hi

/-- **(E3) on a domain** (Core, `def:evaluation-pairs`): if the bounds of the form of all the layers
are at most `τ`, then `a_i‖A'‖ ≤ τ` on the bonds in `X` with the first end in `Ω_i`. -/
theorem form_le_of_mem_Ω (h : IsLayerPairRep C G βd Br D.Ω n bd q U A' F) {τ : ℝ}
    (hτ : ∀ m ≤ n, bd.form m ≤ τ) {i : ℕ} (hi : i ≤ n) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn X) (hbΩ : b.2 ∈ D.Ω i) : C.spacing i * ‖A' b.1 b.2‖ ≤ τ := by
  obtain ⟨m, him, hmn, hxm⟩ := D.exists_mem_layerOf hi (mem_bondsIn.1 hb).1 hbΩ
  exact (mul_le_mul_of_nonneg_right (C.spacing_monotone him) (norm_nonneg _)).trans
    ((h.form_le m hmn b hb hxm).trans (hτ m hmn))

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of a pair on the layers** (Core, the proof of `lem:real-point`, `M^n(𝐔) =
e^{i𝔠}M^n(U)`, on every layer): there are `c > 0` and `K ≥ 0`, depending on `G`, `r` and `L`, with
the following property.  Let `𝐔 = e^{ia₀A'}U` be the configuration of a pair on `X` with the
explicit conditions of `def:evaluation-pairs` for the sequence `D`, `Ω_{n+1} = ∅`, whose bounds of
the plaquettes are at most `α ≤ c` and of the form at most `τ ≤ c`.  Let the domains of `D'` lie in
those of `D`, and let `U₀` be a gauge field which is `U` on the bonds of `X`.  Then
`M^i(𝐔) = e^{iB}M^i(U₀)` on the bonds of the layer `i` of `D'` whose blocks lie in `X`, with `B` in
`𝔤^c` and `‖B‖ ≤ Kτ`. -/
theorem exists_isMoveOn_averages (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {βd Br : ℝ} {e e' : ℕ}
      {he : e ≤ C.mT} {he' : e' ≤ C.mT} {R R' : ℕ} {D : DomainSeq C.toScales e he R}
      {D' : DomainSeq C.toScales e' he' R'}, 2 * C.L ≤ R' * C.L ^ e' → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ {n : ℕ}, D.Ω (n + 1) = ∅ → ∀ {bd : LayerBounds} {X : Finset (Site C.size)}
      {q : PairOn N X} {U₀ : GField G C.size} {U : SupportField G X} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size}, SupportField.restrict X U₀ = U →
      IsLayerPairRep C G βd Br D.Ω n bd q U A' F →
      ∀ {α τ : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ τ → τ ≤ c → (∀ m ≤ n, bd.plaq m ≤ α) →
      (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ {i : ℕ} (hi : i ≤ C.k) {T : Finset (Fin 4 × Site (C.cellNum i))},
      T ⊆ D'.layerBonds i hi → (∀ b ∈ T, C.bondCells hi b ⊆ X) →
      G.IsMoveOn T ((Data.averages hr U₀).toComplex i) (K * τ)
        (C.complexAverages q.toConfig i) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isMoveOn_fieldAverage_bondCells hr hG L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, 0, one_pos, le_rfl, fun {C} hC ↦ absurd hC C.L_pos.ne'⟩
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨min (c / L ^ 2) (c / L), K * L, by positivity, by positivity, ?_⟩
  rintro C rfl βd Br e e' he he' R R' D D' hRM hΩ n hn bd X q U₀ U A' F hU h α τ hα hαc hτ hτc hbα
    hbτ i hi T hT hTX
  rw [le_min_iff, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)] at hαc hτc
  -- the blocks of the bonds lie in `Ω_{i-1}`
  have hcells {b} (hb : b ∈ T) : C.bondCells hi b ⊆ X ∩ D.Ω (i - 1) :=
    subset_inter (hTX b hb) ((D'.bondCells_subset_Ω_pred hRM hi (hT hb)).trans (hΩ _))
  have hin {b} (hb : b ∈ T) : i - 1 ≤ n :=
    D.le_of_mem_of_eq_empty (mem_inter.1 (hcells hb (C.centre_mem_bondCells_left hi b))).2 hn
  have hsp : C.spacing i ≤ C.L * C.spacing (i - 1) := by
    obtain _ | m := i
    · exact le_mul_of_one_le_left (C.spacing_pos 0).le hL₁
    · rw [Nat.add_sub_cancel, C.spacing_succ]
  have h₀ := C.spacing_pos 0
  have hi₀ := C.spacing_pos i
  have hi₁ := C.spacing_pos (i - 1)
  have key := H rfl C.two_le_mT (hn := hi) (U := U₀) (A := A') (T := T)
    (α := α * (C.L : ℝ) ^ 2) (t := C.L * τ) (by positivity) hαc.1 (by rw [mul_comm]; exact hτc.2)
    (fun b hb ↦ ?_) fun b hb d hd ↦ ?_
  · intro b hb
    obtain ⟨B, hB, hBn, e⟩ := key b hb
    refine ⟨B, hB, hBn.trans_eq (by ring), ?_⟩
    rw [Data.toComplex_apply, Data.averages_apply_of_le _ _ hi, Scales.complexAverages_of_le _ hi]
    refine Eq.trans (Scales.complexAverage_congr fun d hd ↦ ?_) e
    have hd' := bondsIn_mono (hTX b hb) hd
    rw [PairOn.toConfig_of_mem q hd', h.eq ⟨d, hd'⟩, moveC, Pi.smul_apply, Pi.smul_apply, smul_smul,
      ← hU]
    rfl
  · exact D.plaqLeOnBlocks_of_mem_layerBonds hRM hΩ hn hα
      (fun j hj ↦ h.plaqDev_le_of_mem_Ω hU hα hbα hj) hi (hT hb) (hTX b hb)
  · have hd' := mem_bondsIn.1 hd
    refine ⟨h.form_mem d (bondsIn_mono (hTX b hb) hd), ?_⟩
    have := h.form_le_of_mem_Ω hbτ (hin hb) (bondsIn_mono (hTX b hb) hd)
      (mem_inter.1 (hcells hb hd'.1)).2
    calc C.spacing i * ‖A' d.1 d.2‖ ≤ C.L * C.spacing (i - 1) * ‖A' d.1 d.2‖ := by gcongr
      _ = C.L * (C.spacing (i - 1) * ‖A' d.1 d.2‖) := by ring
      _ ≤ _ := by gcongr

/-- **The averages of the gauge field of a pair are regular data** (Core, (E1) of
`def:evaluation-pairs` with `lem:two-minimisers`(i)), on a set `W ⊆ X` with the collar of `D'`, for
a sequence `D'` with domains in those of `D`: with the constant `2L²α`.  The averages are those of
any gauge field `U₀` which is `U` on the bonds of `X`. -/
theorem isRegularData_averages (h : IsLayerPairRep C G βd Br D.Ω n bd q U A' F)
    (hU : SupportField.restrict X U₀ = U) (hr : G.IsLogRadius r) {e' : ℕ} {he' : e' ≤ C.mT} {R' : ℕ}
    {D' : DomainSeq C.toScales e' he' R'} (hRM : 2 * C.L ≤ R' * C.L ^ e')
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hn : D.Ω (n + 1) = ∅) {W : Finset (Site C.size)} (hWX : W ⊆ X)
    (hW : D'.HasCollar W) {α : ℝ} (hα₀ : 0 ≤ α)
    (hαc : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r C.L) (hα : ∀ m ≤ n, bd.plaq m ≤ α) :
    IsRegularData hr D' W (Data.averages hr U₀) (2 * ((C.L : ℝ) ^ 2 * α)) :=
  D.isRegularData_averages_of_mem_Ω hr hRM hΩ hn hWX hW hα₀ hαc fun _ hj ↦
    h.plaqDev_le_of_mem_Ω hU hα₀ hα hj

/-- **The plaquettes of the averages `M^n(U₀)` in the last domain** (Core, (E1) of
`def:evaluation-pairs` with `prop:regular-averages`(ii)), for a gauge field `U₀` which is `U` on the
bonds of `X`: at most `2α` in a union `Z ⊆ X ∩ Ω_n` of cells of `T^{(n)}`.  With this the hypotheses
of `lem:label-data-complex` on `V = M^n(U₀)` come from the conditions of the pair. -/
theorem plaqSmallOn_averages (h : IsLayerPairRep C G βd Br D.Ω n bd q U A' F)
    (hU : SupportField.restrict X U₀ = U) (hr : G.IsLogRadius r) {hn : n ≤ C.k}
    {Z : Finset (Site C.size)} (hZX : Z ⊆ X)
    (hZΩ : Z ⊆ D.Ω n) (hZ : (C.cells n hn).IsUnion Z) {α : ℝ} (hα₀ : 0 ≤ α)
    (hαc : α ≤ regAvgSmallConst G r C.L) (hα : ∀ m ≤ n, bd.plaq m ≤ α) :
    C.PlaqSmallOn n hn Z (2 * α) (Data.averages hr U₀ n) := by
  rw [Data.averages_apply_of_le _ _ hn]
  exact Scales.plaqSmallOn_fieldAverage hr hn hZ hα₀ hαc fun p hp ↦
    h.plaqDev_le_of_mem_Ω hU hα₀ hα le_rfl p (mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1,
      (mem_plaquettesIn.1 hp).2.trans (subset_inter hZX hZΩ)⟩)

end IsLayerPairRep

end CoreLean.WilsonLoop
