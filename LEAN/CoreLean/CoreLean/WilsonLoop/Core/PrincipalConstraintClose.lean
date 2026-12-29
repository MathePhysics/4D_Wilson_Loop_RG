module

public import CoreLean.RetainedLandauConstraintDataBound
public import CoreLean.WilsonLoop.Core.PrincipalConstraintNearOne
public import CoreLean.WilsonLoop.Core.RegularDataBridge

/-!
# The constraint field of two sets of data which are near each other

The constraint field of Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:constraint-field`,
`𝖻(V, V₀)(c) = (i a_j)⁻¹ log(m_j(c₋)⁻¹ V(c) m_j(c₊) V₀(c)⁻¹)`, for data `V`, `V₀` with values in `G`
which are within `α` of each other, the plaquettes of one of them being small: it has values in `𝔤`
and `a_j‖𝖻(V, V₀)(c)‖ ≤ 480 L α` (Core, `lem:landau-constraint`(ii)).

Upstream's form `CoreLean.RetainedGauge.retained_layerConstraintData_bound_of_row_plaquettes` is for
data on the whole torus and for `V₀` the averages of a fine field with small plaquettes.  Here the
statement is local: at one bond `c`, with hypotheses on the bonds which the constraint field reads
there.  So it applies to data which are known in a part of the lattice only, as those of a component
of a label.  Neither set of data need be near `1`; for data near `1` see
`Core/PrincipalConstraintNearOne.lean`, where the values may be complex.

## Main statements

* `RetainedGauge.exists_constraintFactor_le_of_close`: the factors `eq:block-mean-factor`.
* `RetainedGauge.exists_principalConstraintField_le_of_close`: the constraint field.
* `DomainSeq.exists_principalConstraintField_toLayer_le`: the same for the data of a sequence of
  domains which are regular in a union of cells.

## References

* Core `lem:landau-constraint`(ii), `lem:close-transports`, `def:constraint-field`,
  `eq:block-mean-factor`, `def:regular-data`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open AxialReference BlockHolonomies BlockPaths LatticeKappa LatticePaths Lattices MultiscaleAverages
  RegularAverages RelativeAverage RetainedCloseTransports RetainedVariational SeqDom
  SequenceAverages SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RetainedGauge

/-- For unitary matrices `‖g₀g⁻¹ - 1‖ = ‖gg₀⁻¹ - 1‖`. -/
theorem norm_mul_inv_sub_one_comm {g g₀ : GLN} (hg : IsU g) (hg₀ : IsU g₀) :
    ‖((g₀ * g⁻¹ : GLN) : Mat) - 1‖ = ‖((g * g₀⁻¹ : GLN) : Mat) - 1‖ := by
  rw [show g₀ * g⁻¹ = (g * g₀⁻¹)⁻¹ by group, norm_inv_sub_one' (hg.mul hg₀.inv)]

/-- **Configurations which are near each other in a set, on the bonds of either orientation**: if
on the positive bonds with both ends in `B` the values of `V` and `V₀` lie in `G` and
`‖V V₀⁻¹ - 1‖ ≤ α`, this holds on the other bonds with both ends in `B`.  In upstream's
`RetainedVariational.dataExtension_oriented_ratio` the values are unitary on the whole lattice. -/
theorem val_mem_and_norm_le_of_forall_pos {m : ℕ} [NeZero m] {V V₀ : Config N m}
    {B : Set (Site m)} {α : ℝ}
    (h : ∀ μ x, x ∈ B → x + unit m μ ∈ B → V μ x ∈ G.carrier ∧ V₀ μ x ∈ G.carrier ∧
      ‖((V μ x * (V₀ μ x)⁻¹ : GLN) : Mat) - 1‖ ≤ α)
    {b : Bond m} (hb : b.site ∈ B) (hb' : b.plus ∈ B) :
    V.val b ∈ G.carrier ∧ V₀.val b ∈ G.carrier ∧
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α := by
  obtain ⟨x, μ, s⟩ := b
  cases s
  · obtain ⟨h₁, h₂, h₃⟩ := h μ (x - unit m μ) hb' (by rwa [sub_add_cancel])
    refine ⟨G.carrier.inv_mem h₁, G.carrier.inv_mem h₂, ?_⟩
    change ‖(((V μ (x - unit m μ))⁻¹ * ((V₀ μ (x - unit m μ))⁻¹)⁻¹ : GLN) : Mat) - 1‖ ≤ α
    generalize V μ (x - unit m μ) = g at h₁ h₃ ⊢
    generalize V₀ μ (x - unit m μ) = g₀ at h₂ h₃ ⊢
    have hg : IsU g := G.unitary _ h₁
    rwa [show g⁻¹ * (g₀⁻¹)⁻¹ = g⁻¹ * (g₀ * g⁻¹) * (g⁻¹)⁻¹ by group, norm_conj_sub_one' hg.inv,
      norm_mul_inv_sub_one_comm hg (G.unitary _ h₂)]
  · exact h μ x hb hb'

variable [NeZero N]

/-- **The factors of the constraint field for data near each other** (Core, the proof of
`lem:landau-constraint`(ii), with `lem:close-transports`): there is `c > 0`, depending on `G` and
`L` only, with the following property.  On the bonds of the block of a point `p ∉ Ω_{n+1}` let the
data `V` and `V₀` of the layer `n` have values in `G` with `‖V V₀⁻¹ - 1‖ ≤ α ≤ c`, and let the
plaquettes of `V` in the block be at most `c`.  Then `m(p)` lies in `G` and `‖m(p) - 1‖ ≤ 48πLα`,
and the principal logarithm gives the same factor as the series. -/
theorem exists_constraintFactor_le_of_close (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ (V V₀ : LBond S → GLN) {n : ℕ}, n < S.k →
      ∀ {p : Tor (ellT S.L S.mT)} {α : ℝ}, p ∉ S.Ω (n + 1) → 0 ≤ α → α ≤ c →
      (∀ μ x, x ∈ block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) →
        x + unit _ μ ∈ block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) →
          layerConfig S V n μ x ∈ G.carrier ∧ layerConfig S V₀ n μ x ∈ G.carrier ∧
          ‖((layerConfig S V n μ x * (layerConfig S V₀ n μ x)⁻¹ : GLN) : Mat) - 1‖ ≤ α) →
      PlaqBoundHS (layerConfig S V n)
        (block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) c →
      (constraintFactor S .mean V V₀ (n + 1) p ∈ G.carrier ∧
        ‖(constraintFactor S .mean V V₀ (n + 1) p : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α) ∧
      principalConstraintFactor S V₀ V (n + 1) p = constraintFactor S .mean V V₀ (n + 1) p := by
  have hGc : IsClosed G.mats := G.isClosed_mats
  obtain ⟨ρ, hρ, hClose⟩ := retained_close_transports G hGc
  rcases Nat.eq_zero_or_pos L with rfl | hL₀
  · exact ⟨1, one_pos, fun S hS ↦ absurd S.three_le_L (by omega)⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast hL₀
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hπ := Real.pi_pos
  have hlog₂ := Real.log_pos one_lt_two
  refine ⟨min (ρ / (200 * Real.sqrt N * L ^ 2)) (min (ρ / (24 * Real.pi * L))
    (Real.log 2 / (96 * Real.pi * L))), by positivity, ?_⟩
  intro S hSL V V₀ n hnk p α hpΩ hα₀ hα hbond hP
  subst hSL
  simp only [le_min_iff] at hα
  obtain ⟨-, hα₂, hα₃⟩ := hα
  rw [le_div_iff₀' (by positivity)] at hα₃
  have hhS : (2 * hS S + 1 : ℕ) = S.L := (L_eq S).symm
  have hsmall : 48 * Real.pi * S.L * α < Real.log 2 := by
    have : 0 ≤ Real.pi * S.L * α := by positivity
    linarith
  have hsize := RetainedInteriorAveragesStep.level_size S hnk
  -- `lem:close-transports`, with the plaquettes of `V`
  have hZ := hClose ρ hρ le_rfl (layerConfig S V n) (layerConfig S V₀ n) _ (hS S) α
    (by have := S.three_le_L; omega)
    (fun b hb hb' ↦ have h := val_mem_and_norm_le_of_forall_pos hbond hb hb'; ⟨h.1, h.2.1⟩)
    (fun μ ν x hx ↦ (hP μ ν x hx).trans ((min_le_left _ _).trans_eq (by rw [hhS])))
    (fun b hb hb' ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := val_mem_and_norm_le_of_forall_pos hbond hb hb'
      rwa [norm_mul_inv_sub_one_comm (G.unitary _ h₁) (G.unitary _ h₂)])
    (hα₂.trans_eq (by rw [hhS]))
  rw [hhS] at hZ
  have hZ' (x) : ∃ Z ∈ G.lie,
      trans (layerConfig S V n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x * (trans
        (layerConfig S V₀ n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ =
        expU (Complex.I • Z) ∧ ‖Z‖ ≤ 48 * Real.pi * S.L * α := by
    obtain ⟨Z, hZ₀, hZ₁, hZ₂⟩ := (hZ x).2.2
    refine ⟨-Z, G.neg_mem_lie hZ₀, ?_, by rwa [norm_neg]⟩
    rw [smul_neg, ← expU_inv', ← hZ₁, mul_inv_rev, inv_inv]
  refine ⟨?_, principalConstraintFactor_eq_of_ratios S V V₀ n p fun x ↦ ?_⟩
  · simp only [constraintFactor, ite_eq_right hpΩ]
    exact expMeanLog_mem_near_of_lie_ratios S G hGc _ (by positivity) hsmall hZ'
  · obtain ⟨Z, -, hZ₁, hZ₂⟩ := hZ' x
    change ‖((trans _ _ (hS S) x * (trans _ _ (hS S) x)⁻¹ : GLN) : Mat) - 1‖ < 1
    rw [hZ₁, expU_val]
    refine norm_exp_sub_one_lt_one ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hZ₂.trans_lt hsmall

/-- **The constraint field of data near each other at a bond** (Core, `lem:landau-constraint`(ii)):
there is `c > 0`, depending on `G` and `L` only, with the following property.  On the bonds which
the constraint field at a bond `c'` of the layer `j` reads, let `V` and `V₀` have values in `G` with
`‖V V₀⁻¹ - 1‖ ≤ α ≤ c`, and let the plaquettes of `V` in the blocks of the ends of `c'` outside
`Ω_j` be at most `c`.  Then `𝖻(V, V₀)(c') ∈ 𝔤` and `a_j‖𝖻(V, V₀)(c')‖ ≤ 480 L α`. -/
theorem exists_principalConstraintField_le_of_close (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ (V V₀ : LBond S → GLN) (c' : LBond S) {α : ℝ},
      α ≤ c →
      (∀ b, criticalRegularConstraintUses S c' b → V b ∈ G.carrier ∧ V₀ b ∈ G.carrier ∧
        ‖((V b * (V₀ b)⁻¹ : GLN) : Mat) - 1‖ ≤ α) →
      (∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT),
        (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) →
        PlaqBoundHS (layerConfig S V n)
          (block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) c) →
      principalConstraintField S V V₀ c' ∈ G.lie ∧
        c'.ac * ‖principalConstraintField S V V₀ c'‖ ≤ 480 * L * α := by
  classical
  obtain ⟨c, hc, hfac⟩ := exists_constraintFactor_le_of_close G L
  obtain ⟨r, hr, hr', hLog⟩ := log_mem_lie G G.isClosed_mats
  have hπ := Real.pi_pos
  refine ⟨min c (r / (96 * Real.pi * L + 1)), by positivity, ?_⟩
  intro S hSL V V₀ c' α hα hV hP
  subst hSL
  obtain ⟨hαc, hαr⟩ := le_min_iff.1 hα
  rw [le_div_iff₀' (by positivity)] at hαr
  obtain ⟨hVc, hV₀c, hc'⟩ := hV c' (Or.inl rfl)
  have hα₀ : 0 ≤ α := (norm_nonneg _).trans hc'
  -- the factors at the ends
  have key (p : Tor (ellT S.L S.mT))
      (hp : p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) :
      (constraintFactor S .mean V V₀ c'.scale p ∈ G.carrier ∧
        ‖(constraintFactor S .mean V V₀ c'.scale p : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α) ∧
      principalConstraintFactor S V₀ V c'.scale p = constraintFactor S .mean V V₀ c'.scale p := by
    have hone : (1 : GLN) ∈ G.carrier ∧ ‖((1 : GLN) : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α :=
      ⟨G.carrier.one_mem, by rw [Units.val_one, sub_self, norm_zero]; positivity⟩
    obtain hs | ⟨n, hs⟩ : c'.scale = 0 ∨ ∃ n, c'.scale = n + 1 := by
      cases c'.scale <;> simp
    · rw [hs]
      exact ⟨hone, rfl⟩
    rw [hs]
    by_cases hpΩ : p ∈ S.Ω (n + 1)
    · simp only [principalConstraintFactor, constraintFactor, ite_eq_left hpΩ]
      exact ⟨hone, trivial⟩
    have hnk : n < S.k := by
      have h : c'.scale ≤ S.k := c'.2.1
      omega
    have hsize := RetainedInteriorAveragesStep.level_size S hnk
    refine hfac S rfl V V₀ hnk hpΩ hα₀ hαc (fun μ x hx hx' ↦ ?_) fun μ ν x hx ↦
      (hP n hs p hp hpΩ μ ν x hx).trans (min_le_left _ _)
    -- a bond of the block is read by the constraint field, or both configurations are `1` there
    have hBm {w} (hw : w ∈ block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) :
        Bm (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) w := by
      obtain ⟨v, hv, rfl⟩ := hw
      exact bm_ofs (by omega) hv
    unfold layerConfig
    dsimp only
    split
    · refine hV _ (Or.inr ⟨n, hs, rfl, p, hp, hpΩ, ?_⟩)
      change Bm _ (hS S) (crd S n (levelPoint S n x)) ∧
        Bm _ (hS S) (crd S n (levelPoint S n x) + unit _ μ)
      rw [RetainedInteriorStraddling.levelCoordinates S hnk.le]
      exact ⟨hBm hx, hBm hx'⟩
    · exact ⟨G.carrier.one_mem, G.carrier.one_mem, by simpa using hα₀⟩
  -- the constraint field is the series, with values in `𝔤`
  obtain ⟨hp, hpe⟩ := key _ (Or.inl rfl)
  obtain ⟨hq, hqe⟩ := key _ (Or.inr rfl)
  obtain ⟨hnear, hnorm⟩ := constraintField_bound_of_endpointFactors S G V V₀ c' hα₀ hVc hV₀c hc'
    (fun y hy ↦ by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hp
      · exact Finset.mem_singleton.1 hy ▸ hq) hαr fun W hW s h₁ h₂ ↦ (hLog W hW s h₁ h₂).2.1
  have he := principalConstraintField_eq_on_chart S V V₀ c' hpe hqe
    (hnear.trans_lt (hr'.trans_lt (by norm_num)))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c'.ac_pos.le] at hnorm
  refine ⟨?_, he ▸ hnorm⟩
  have hQ : constraintDataQuotient S V V₀ c' ∈ G.carrier := G.carrier.mul_mem
    (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem hp.1) hVc) hq.1)
    (G.carrier.inv_mem hV₀c)
  have h := G.smul_mem_lie (hLog _ hQ r hnear le_rfl).1 c'.ac⁻¹
  rw [smul_smul, show ((c'.ac⁻¹ : ℝ) : ℂ) * (1 / Complex.I) = (Complex.I * (c'.ac : ℂ))⁻¹ by
    rw [Complex.ofReal_inv, one_div, mul_inv_rev]] at h
  exact he ▸ h

end RetainedGauge

/-! ### The data of a sequence of domains -/

namespace WilsonLoop

open RetainedGauge

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **On a plaquette inside the layers upstream's configuration of the data is `V_j`**: on a
plaquette of `T^{(j)}` with all corners in `Ω_j \ Ω_{j+1}`, upstream's `layerConfig` of the data has
the holonomy of `V_j`, as upstream's data at the level `j` (`Data.plaq_dataAtLevel_cast_of_subset`):
the bonds of the plaquette are bonds of the layer. -/
theorem Data.plaq_layerConfig_cast_of_subset (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {y : Site (S.cellNum j)} {μ ν : Fin 4}
    (hp : DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ D.Ω j \ D.Ω (j + 1)) :
    plaq (layerConfig D.toSeqDom (V.toLayer D) j) μ ν (y.cast (D.cellNum_eq_nn hj)) =
      plaq (V j).toConfig μ ν y := by
  have hb : ∀ b : Fin 4 × Site (S.cellNum j),
      (S.cells j hj).centre b.2 ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν) →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν) →
        layerConfig D.toSeqDom (V.toLayer D) j b.1 (b.2.cast (D.cellNum_eq_nn hj)) =
          dataAtLevel D.toSeqDom (V.toLayer D) j b.1 (b.2.cast (D.cellNum_eq_nn hj)) :=
    fun b h₁ h₂ ↦ by
      have h := D.mem_layerBonds.2 ⟨Or.inl (Finset.mem_sdiff.1 (hp h₁)).1,
        (Finset.mem_sdiff.1 (hp h₁)).2, (Finset.mem_sdiff.1 (hp h₂)).2⟩
      rw [layerConfig_cast_of_mem_layerBonds D V hj h, dataAtLevel_cast_of_mem_layerBonds D V hj h]
  obtain ⟨c₀, c₁, c₂, c₃, c₃'⟩ := DomainSeq.centre_mem_plaqCornerSites hj y μ ν
  rw [← plaq_dataAtLevel_cast_of_subset D V hj hp, plaq_eq, plaq_eq, ← Site.cast_add_unit,
    ← Site.cast_add_unit, hb (μ, y) c₀ c₁, hb (ν, y + unit _ μ) c₁ c₃, hb (μ, y + unit _ ν) c₂ c₃',
    hb (ν, y) c₀ c₂]

/-- **The plaquettes in the block of an end of a bond outside its domain** (Core, `def:regular-data`
and the remark after it; `lem:landau-constraint`(ii)): let the data `V` be regular inside the layers
on `X` with the constant `α`, let `X` be a union of cells of the scale `n + 1` of the bond `c'` of
the layers, which contains the ends of `c'`, and let `p` be an end of `c'` outside `Ω_{n+1}`.  Then
the plaquettes of the data of the layer `n` in the block of `p` are at most `α`: for `2L ≤ RM` the
block lies in the layer `n`. -/
theorem DomainSeq.plaqBoundHS_layerConfig_of_isInteriorRegular (hRM : 2 * S.L ≤ R * S.L ^ e)
    {V : Data G S} {X : Finset (Site S.size)} {α : ℝ} (hV : V.IsInteriorRegular D X α)
    {c' : LBond D.toSeqDom} (hX : (S.cells c'.scale c'.2.1).IsUnion X)
    (hc'X : (c'.1.2.2, D.lbondSite c') ∈ S.bondsWithin c'.scale c'.2.1 X) {n : ℕ}
    (hn : c'.scale = n + 1) {p : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)}
    (hp : p = c'.val.2.1 ∨ p = D.toSeqDom.bend c'.scale c'.val.2.1 c'.val.2.2)
    (hpΩ : p ∉ D.toSeqDom.Ω (n + 1)) :
    PlaqBoundHS (layerConfig D.toSeqDom (V.toLayer D) n)
      (block (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n (crd D.toSeqDom (n + 1) p))
        (hS D.toSeqDom)) α := by
  have hnk : n < S.k := by
    have h : c'.scale ≤ S.k := c'.2.1
    omega
  -- the other end of the bond lies in the domain, so the block of `p` lies in the layer `n`
  obtain ⟨hpT, q, hq, hpq⟩ : p ∈ D.toSeqDom.TL (n + 1) ∧ ∃ q ∈ D.toSeqDom.Ω (n + 1),
      dist p q ≤ sp D.toSeqDom.L D.toSeqDom.k (n + 1) := by
    have hT : c'.val.2.1 ∈ D.toSeqDom.TL c'.scale := c'.2.2.1
    have hΩ : c'.val.2.1 ∈ D.toSeqDom.Ω c'.scale ∨
        D.toSeqDom.bend c'.scale c'.val.2.1 c'.val.2.2 ∈ D.toSeqDom.Ω c'.scale := by
      rw [SFBounds.bend_eq_step]
      exact c'.2.2.2.1
    have hd := D.toSeqDom.dist_bend c'.scale c'.val.2.1 c'.val.2.2
    have hT' := SeqDom.bend_mem D.toSeqDom hT c'.val.2.2
    rw [hn] at hp hΩ hd hT hT'
    rcases hp with rfl | rfl
    · exact ⟨hT, _, hΩ.resolve_left hpΩ, hd⟩
    · exact ⟨hT', _, hΩ.resolve_right hpΩ, by rwa [dist_comm]⟩
  have hΓ := constraintExterior_child_layer D.toSeqDom hRM hnk hpT hpΩ hq hpq
  dsimp only at hΓ
  have hsize := RetainedInteriorAveragesStep.level_size D.toSeqDom hnk
  set z := up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n (crd D.toSeqDom (n + 1) p)
  have hBm {w} (hw : w ∈ block z (hS D.toSeqDom)) : Bm z (hS D.toSeqDom) w := by
    obtain ⟨v, hv, rfl⟩ := hw
    exact bm_ofs (by omega) hv
  -- the bonds of the block are bonds of the layer which the constraint field reads
  have key (y : Site (S.cellNum n)) (μ : Fin 4)
      (hy : y.cast (D.cellNum_eq_nn hnk.le) ∈ block z (hS D.toSeqDom))
      (hy' : (y + unit _ μ).cast (D.cellNum_eq_nn hnk.le) ∈ block z (hS D.toSeqDom)) :
      ((S.cells n hnk.le).centre y ∈ D.Ω n \ D.Ω (n + 1) ∧
        (S.cells n hnk.le).centre (y + unit _ μ) ∈ D.Ω n \ D.Ω (n + 1)) ∧
      (S.cells n hnk.le).centre y ∈ X ∧ (S.cells n hnk.le).centre (y + unit _ μ) ∈ X := by
    have h₀ := D.mem_layer.1 ((D.levelPoint_cast_mem_Γ_iff hnk.le y).1 (hΓ _ (hBm hy)))
    have h₁ := D.mem_layer.1 ((D.levelPoint_cast_mem_Γ_iff hnk.le _).1 (hΓ _ (hBm hy')))
    refine ⟨⟨h₀, h₁⟩, ?_⟩
    have hb : (μ, y) ∈ D.layerBonds n hnk.le :=
      D.mem_layerBonds.2 ⟨.inl (Finset.mem_sdiff.1 h₀).1, (Finset.mem_sdiff.1 h₀).2,
        (Finset.mem_sdiff.1 h₁).2⟩
    have hu : criticalRegularConstraintUses D.toSeqDom c' (D.toLBond hnk.le (μ, y) hb) := by
      rw [← D.mk_levelPoint_cast_eq_toLBond hnk.le hb
        ((D.isLayerBond_levelPoint_cast_iff hnk.le (μ, y)).2 hb)]
      refine Or.inr ⟨n, hn, rfl, p, hp, hpΩ, ?_⟩
      change Bm z _ (crd D.toSeqDom n (levelPoint D.toSeqDom n _)) ∧
        Bm z _ (crd D.toSeqDom n (levelPoint D.toSeqDom n _) + unit _ μ)
      rw [RetainedInteriorStraddling.levelCoordinates D.toSeqDom hnk.le]
      exact ⟨hBm hy, by simpa only [Site.cast_add_unit] using hBm hy'⟩
    have := (DomainSeq.mem_bondsWithin_of_uses hX hc'X hu).2
    rw [D.lbondSite_toLBond] at this
    exact Scales.mem_bondsWithin.1 this
  intro μ ν x hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hnk.le) x
  obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ := hx
  rw [← Site.cast_add_unit] at hx₁ hx₂ hx₃
  rw [← Site.cast_add_unit] at hx₃
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := key y μ hx₀ hx₁
  obtain ⟨⟨-, a₂⟩, -, b₂⟩ := key y ν hx₀ hx₂
  obtain ⟨⟨-, a₃⟩, -, b₃⟩ := key (y + unit _ μ) ν hx₁ hx₃
  have hsub {Y : Finset (Site S.size)} (h₀ : (S.cells n hnk.le).centre y ∈ Y)
      (h₁ : (S.cells n hnk.le).centre (y + unit _ μ) ∈ Y)
      (h₂ : (S.cells n hnk.le).centre (y + unit _ ν) ∈ Y)
      (h₃ : (S.cells n hnk.le).centre (y + unit _ μ + unit _ ν) ∈ Y) :
      DomainSeq.plaqCornerSites n hnk.le (y, μ, ν) ⊆ Y := by
    simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h₀, h₁, h₂, h₃⟩
  rw [Data.plaq_layerConfig_cast_of_subset V hnk.le (hsub a₀ a₁ a₂ a₃)]
  exact hV n hnk.le (y, μ, ν) (hsub a₀ a₁ a₂ a₃) (hsub b₀ b₁ b₂ b₃)

/-- **The constraint field of regular data and of data near them** (Core,
`lem:landau-constraint`(ii)): there is `c > 0`, depending on `G` and `L` only, with the following
property.  Let `2L ≤ RM`, and let `X` be a union of cells of the scale of a bond `c'` of the layers
which contains the ends of `c'`.  Let `V` be regular inside the layers on `X` with the constant `c`,
and let `V₀` be within `α ≤ c` of `V` on the bonds in `X` of the layers up to the one of `c'`.  Then
`𝖻(V, V₀)(c') ∈ 𝔤` and `a_j‖𝖻(V, V₀)(c')‖ ≤ 480 L α`. -/
theorem DomainSeq.exists_principalConstraintField_toLayer_le [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R}, S.L = L → 2 * S.L ≤ R * S.L ^ e →
      ∀ {V V₀ : Data G S} {X : Finset (Site S.size)} {α : ℝ}, 0 ≤ α → α ≤ c →
      V.IsInteriorRegular D X c → ∀ c' : LBond D.toSeqDom,
      (S.cells c'.scale c'.2.1).IsUnion X →
      (c'.1.2.2, D.lbondSite c') ∈ S.bondsWithin c'.scale c'.2.1 X →
      (∀ i hi, i ≤ c'.scale → ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi X →
        bondDeviation (V i) (V₀ i) b ≤ ENNReal.ofReal α) →
      principalConstraintField D.toSeqDom (V.toLayer D) (V₀.toLayer D) c' ∈ G.lie ∧
        c'.ac * ‖principalConstraintField D.toSeqDom (V.toLayer D) (V₀.toLayer D) c'‖ ≤
          480 * L * α := by
  obtain ⟨c, hc, H⟩ := exists_principalConstraintField_le_of_close G L
  refine ⟨c, hc, ?_⟩
  intro S e he R _ D hSL hRM V V₀ X α hα hαc hV c' hX hc'X hdev
  refine H D.toSeqDom hSL (V.toLayer D) (V₀.toLayer D) c' hαc
    (fun b hb ↦ ⟨V.toLayer_mem D b, V₀.toLayer_mem D b, ?_⟩)
    fun n hn p hp hpΩ ↦ D.plaqBoundHS_layerConfig_of_isInteriorRegular hRM hV hX hc'X hn hp hpΩ
  obtain ⟨hs, hbX⟩ := DomainSeq.mem_bondsWithin_of_uses hX hc'X hb
  have h := hdev _ _ hs _ (D.mem_layerBonds_lbondSite b) hbX
  rw [bondDeviation_le_ofReal_iff hα] at h
  exact h

end WilsonLoop

end CoreLean
