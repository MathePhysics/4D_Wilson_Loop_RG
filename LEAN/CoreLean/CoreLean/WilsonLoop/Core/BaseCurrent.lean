module

public import CoreLean.WilsonLoop.Core.BaseOfProduct
public import CoreLean.WilsonLoop.Core.ChainEntries
public import CoreLean.WilsonLoop.Core.ConstructionPairField
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.PairAction

/-!
# The current of the base — layer bounds and formation of pairs

## Main definitions

* `EvaluationRadii.IsValidForBaseCurrent` collects the bounds on `β`, `L` and the growth of `ρ₀`.
* `ConstructionClasses.HasRootCurrents` says that the second entries of the minimiser and chain
  roots of kinds (i) and (ii) are the currents of their configurations at the interior bonds.

## Main statements

* `exists_mem_layerOf_of_subset` compares the layers of two nested labels.
* `HasLayerDivergenceConditions.restrict` proves Core `lem:base-current`(i) for both choices
  of factors, keeping the same forms.
* `IsConstructionPair.hasBaseCurrentConditions` and `hasBaseCurrentConditions_scaled` prove
  `lem:base-current`(ii) by induction on the formation.
* `PairOn.IsStep.scaled_iff` proves `lem:base-current`(iii) for a given formation.
  When the scale `g` of `P'` is `j`, a free field or twist satisfying the explicit conditions with
  radii `θρ` belongs to the small set by this formation exactly when the current of the base of `P'`
  satisfies (E4) on `X` with those radii. When `g > j`, as for every moved pair, this bound follows
  by restriction.
* `PairOn.IsStep.mem_constructionPairs_of_plusBounds` and
  `.mem_scaledConstructionPairs_of_scaledBounds` give membership without retaining the formation.

## Implementation notes

The growth estimate of Core `lem:factor-field`(i) supplies the bound on `ρ₀` via
`EvaluationRadii.IsValidForBaseCurrent.of_sqrt`. Counting pairs by the first site permits the use of
`SecondEntryForms.IsOfSizeOn.of_forall_mem` even across layers.

The sets existentially quantify the gauge field and the field of the move. The converse in
(iii) therefore concerns the given formation. For instance, a free field can undo the field
of a root and give the trivial pair with second entry zero. The trivial formation has base
one, whereas the free-field formation retains the original root as its base.

## References

Core `lem:base-current`, `lem:factor-field`, `def:evaluation-pairs`, `eq:layer-factor-plus`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace CoreLean.WilsonLoop

/-- A site in layer `l` lies in some layer `m ≥ l` of the containing label
(Core `lem:base-current`(i)). -/
theorem exists_mem_layerOf_of_subset {n : ℕ} {Ω Ω' : ℕ → Finset (Site n)}
    {X Y : Finset (Site n)} {l j g : ℕ} {x : Site n} (hXY : X ⊆ Y) (hjg : j ≤ g)
    (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) (hl : l ≤ j) (hx : x ∈ layerOf Ω j X l) :
    ∃ m, l ≤ m ∧ m ≤ g ∧ x ∈ layerOf Ω' g Y m := by
  obtain ⟨hxX, hxΩ⟩ := mem_inter.1 (layerOf_subset_inter Ω X hl hx)
  exact exists_mem_layerOf (hl.trans hjg) (hXY hxX) (hΩ l hl hxΩ)

variable {N : ℕ} {C : CubeSystem} {R : EvaluationRadii} {l m j g : ℕ}

/-- The numerical hypotheses of Core `lem:base-current` on the evaluation radii, the layer
parameter `β` and blocking factor `L`. Growth is required through scale `k` only. At
`k = ⊤` this is unrestricted growth. The bounds on `θ` and `C_J` belong to `EvaluationRadii`. -/
structure EvaluationRadii.IsValidForBaseCurrent (R : EvaluationRadii) (β : ℝ) (L : ℕ)
    (k : ℕ∞) : Prop where
  /-- Upper bound for the parameter of the layer factors. -/
  β_le : β ≤ 1 / 4
  /-- Lower bound for the blocking factor. -/
  eleven_le_L : 11 ≤ L
  /-- Growth of the plaquette radii between scales. -/
  growth₀ : ∀ i g : ℕ, i < g → (g : ℕ∞) ≤ k → R.ρ₀ g ≤ 3 / 4 * 2 ^ (g - i) * R.ρ₀ i

/-- Growth through a later scale suffices for earlier scales (Core `lem:base-current`). -/
theorem EvaluationRadii.IsValidForBaseCurrent.mono {β : ℝ} {L : ℕ} {k k' : ℕ∞}
    (h : R.IsValidForBaseCurrent β L k) (hk : k' ≤ k) : R.IsValidForBaseCurrent β L k' :=
  ⟨h.β_le, h.eleven_le_L, fun i g hig hg ↦ h.growth₀ i g hig (hg.trans hk)⟩

/-- At `k = ⊤`, the growth condition of Core `lem:base-current` holds at every scale. -/
theorem EvaluationRadii.IsValidForBaseCurrent.radiusGrowth {β : ℝ} {L : ℕ}
    (h : R.IsValidForBaseCurrent β L ⊤) : RadiusGrowth R.ρ₀ :=
  fun i g hig ↦ h.growth₀ i g hig le_top

/-- The square-root estimate of Core `lem:factor-field`(i) through scale `k` gives the
growth needed for `lem:base-current`. -/
theorem EvaluationRadii.IsValidForBaseCurrent.of_sqrt {β β₀ : ℝ} {L : ℕ} {k : ℕ∞}
    (hβ : β ≤ 1 / 4) (hL : 11 ≤ L) (hβ₀ : (1 + β₀) ^ 2 ≤ 2)
    (h : ∀ i g : ℕ, i < g → (g : ℕ∞) ≤ k →
      R.ρ₀ g ≤ (1 + β₀) * Real.sqrt ((g - i : ℕ) : ℝ) * R.ρ₀ i) :
    R.IsValidForBaseCurrent β L k :=
  ⟨hβ, hL, fun i g hig hg ↦ radius_le_of_sqrt (R.ρ₀_pos i).le hβ₀ hig (h i g hig hg)⟩

/-- The radii of Core `lem:factor-field`(ii) suffice for `lem:base-current` on the same
range of scales. No growth is required above `k`. -/
theorem EvaluationRadii.IsValidForFactorField.isValidForBaseCurrent {β β₀ c : ℝ} {L k : ℕ}
    (h : R.IsValidForFactorField β₀ c k) (hβ : β ≤ 1 / 4) (hL : 11 ≤ L)
    (hβ₀ : (1 + β₀) ^ 2 ≤ 2) : R.IsValidForBaseCurrent β L k := by
  refine .of_sqrt hβ hL hβ₀ fun i g hig hg ↦ ?_
  rw [Nat.cast_sub hig.le]
  exact h.growth i g hig (Nat.cast_le.mp hg)

-- Only the two radii at the layers in question enter the spacing estimate.
private theorem sq_spacing_div_mul_le_of_growth {ρ : ℕ → ℝ}
    (hρ : 0 ≤ ρ l) (hL : 11 ≤ C.L) (hlm : l < m)
    (h : ρ m ≤ 3 / 4 * 2 ^ (m - l) * ρ l) :
    (C.spacing l / C.spacing m) ^ 2 * ρ m ≤ 1 / 16 * ρ l := by
  have hL' : (11 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hp : (0 : ℝ) < C.L := by linarith
  have hpow : (12 : ℝ) * 2 ^ (m - l) ≤ ((C.L : ℝ) ^ (m - l)) ^ 2 := by
    calc
      _ ≤ (12 : ℝ) ^ (m - l) * 2 ^ (m - l) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  rw [C.spacing_div_spacing_eq_inv_pow hlm.le, inv_pow, inv_mul_le_iff₀ (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_right hpow hρ]

/-- Two powers of the spacing absorb the growth of the radius between distinct layers
(Core `lem:base-current`(i)). -/
theorem RadiusGrowth.sq_spacing_div_mul_le {ρ : ℕ → ℝ} (h : RadiusGrowth ρ)
    (hρ : 0 ≤ ρ l) (hL : 11 ≤ C.L) (hlm : l < m) :
    (C.spacing l / C.spacing m) ^ 2 * ρ m ≤ 1 / 16 * ρ l :=
  sq_spacing_div_mul_le_of_growth hρ hL hlm (h l m hlm)

/-- The `ρ⁺` bound at the old layer gives the `θρ` bound at the new layer whenever the scale
or the layer decreases (Core `lem:base-current`(i)). -/
theorem EvaluationRadii.size_plusBounds_le_scaledBounds {β : ℝ} (hβ₀ : 0 ≤ β)
    (hR : R.IsValidForBaseCurrent β C.L m) (hl : l ≤ j) (hlm : l ≤ m) (hlt : j < g ∨ l < m) :
    (C.spacing l / C.spacing m) ^ 2 * (R.plusBounds β g).size m ≤
      (R.scaledBounds β j).size l := by
  unfold plusBounds scaledBounds scaledBy
  rw [LayerBounds.explicit_size, LayerBounds.explicit_size, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans R.one_le_CJ)
  have hβ := hR.β_le
  have hθ := R.θ_pos
  rcases hlm.eq_or_lt with rfl | h
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    rw [div_self (C.spacing_pos l).ne', one_pow, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (R.ρ₀_pos l).le
    exact (le_add_of_nonneg_right (by positivity)).trans
      (layer_sum_le R.half_le_θ R.θ_lt_one.le hβ₀ hβ hl (show j ≤ n by omega)).1
  · have hfac := layerFactorPlus_le_one hθ.le R.θ_lt_one.le hβ₀ (by linarith) g m
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (R.ρ₀_pos m).le hfac)
      (sq_nonneg _)).trans ?_
    refine (sq_spacing_div_mul_le_of_growth (R.ρ₀_pos l).le hR.eleven_le_L h
      (hR.growth₀ l m h le_rfl)).trans
      (mul_le_mul_of_nonneg_right ?_ (R.ρ₀_pos l).le)
    exact (le_add_of_nonneg_right (by positivity)).trans
      (layer_sum_le R.half_le_θ R.θ_lt_one.le hβ₀ hβ hl le_rfl).2

variable [NeZero N] {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {Ω Ω' : ℕ → Finset (Site C.size)} {X Y : Finset (Site C.size)} {bd : LayerBounds}

/-- The same three forms meet all five bounds on the smaller domain
(Core `lem:base-current`(i)), including pairs whose second site lies in another layer. -/
theorem SecondEntryForms.isOfSizeOn_layerOf_subset {F : SecondEntryForms N C.size}
    {V : Config N C.size} (h : ∀ m ≤ g, F.IsOfSizeOn V Y (layerOf Ω' g Y m) m P.βd (bd.size m))
    (hd : bd = R.scaledBounds P.β g ∨ bd = R.plusBounds P.β g)
    (hR : R.IsValidForBaseCurrent P.β C.L g)
    (hXY : X ⊆ Y) (hjg : j ≤ g) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) (hl : l ≤ j) :
    F.IsOfSizeOn V X (layerOf Ω j X l) l P.βd
      ((if j < g then R.scaledBounds P.β j else bd).size l) := by
  refine IsOfSizeOn.of_forall_mem fun x hx ↦ ?_
  obtain ⟨m, hlm, hmg, hxm⟩ := exists_mem_layerOf_of_subset hXY hjg hΩ hl hx
  refine ⟨_, hxm, ?_⟩
  have hs := (h m hmg).mono hXY (Subset.refl _)
  by_cases hlt : j < g ∨ l < m
  · have hle := EvaluationRadii.scaledBounds_leUpTo_plusBounds (R := R) (j := g)
      P.β_pos.le P.β_lt_one.le
    have hp : bd.size m ≤ (R.plusBounds P.β g).size m := by
      rcases hd with rfl | rfl
      · exact (hle m hmg).2.1
      · exact le_rfl
    have h0 := (R.nonnegUpTo_plusBounds P.β_pos.le P.β_lt_one.le m hmg).2.1
    refine ((hs.mono_const hp).of_scale_le hlm h0 P.βd_pos.le).mono_const
      ((R.size_plusBounds_le_scaledBounds P.β_pos.le (hR.mono (Nat.cast_le.mpr hmg))
        hl hlm hlt).trans ?_)
    split
    · exact le_rfl
    · obtain rfl : j = g := by omega
      rcases hd with rfl | rfl
      · exact le_rfl
      · exact (hle l hl).2.1
  · obtain rfl : l = m := by omega
    rw [ite_eq_right (by omega : ¬j < g)]
    exact hs

/-- **Restriction of (E4)** (Core `lem:base-current`(i)).  At a finer scale both inputs give
`θρ`.  At the same scale the factors are unchanged.  The target scale is within the lattice
cutoff so that the Hölder transports read only the restricted gauge field. -/
theorem HasLayerDivergenceConditions.restrict {U : SupportField G Y}
    {J : bondsIn Y → Matrix (Fin N) (Fin N) ℂ}
    (h : HasLayerDivergenceConditions P Ω' bd g U J)
    (hd : bd = R.scaledBounds P.β g ∨ bd = R.plusBounds P.β g)
    (hR : R.IsValidForBaseCurrent P.β C.L g)
    (hXY : X ⊆ Y) (hjg : j ≤ g) (hj : j ≤ C.k) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) :
    HasLayerDivergenceConditions P Ω (if j < g then R.scaledBounds P.β j else bd) j
      (SupportField.restrict X (U.extend 1)) (fun b ↦ J ⟨b, bondsIn_mono hXY b.2⟩) := by
  obtain ⟨F, hF, hs⟩ := h
  have hU := (SupportField.eqOnBondsIn_toConfig_extend_restrict X (U.extend 1) 1).symm
  exact ⟨F, (hF.restrict hXY).congr hU, fun _ hl ↦
    (F.isOfSizeOn_layerOf_subset hs hd hR hXY hjg hΩ hl).congr hU (hl.trans hj)⟩

/-! ### The second entries of roots and covariance -/

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Base

variable {n : ℕ} [NeZero n] {Z T : Finset (Site n)} {a : ℂ} {hG : G.LieInput}
  {p : PairOn N Z} {B : Form1 N n}

omit [NeZero N] in
/-- Restriction preserves agreement with the pair of the base at the interior bonds
(Core `lem:base-current`(ii), kind (ii)). -/
theorem PairOn.EqOnInterior.restrict_basePair (h : p.EqOnInterior (p.basePair a hG B))
    (hTZ : T ⊆ Z) : (p.restrict hTZ).EqOnInterior ((p.restrict hTZ).basePair a hG B) :=
  (h.restrict hTZ).trans (((p.toConfig_restrict hTZ).expMul a (-B)).symm.eqOnInterior_ofCurrent
    a hG)

omit [NeZero N] in
/-- The pair of any configuration has its current at every interior bond, also when computed
from the continuation by one (Core `lem:base-current`(ii), `def:chain-entries`(iii)). -/
theorem PairOn.eqOnInterior_basePair_ofCurrent (a : ℂ) (hG : G.LieInput) (V : Config N n) :
    (ofCurrent a hG Z V).EqOnInterior ((ofCurrent a hG Z V).basePair a hG 0) := by
  rw [basePair, base_zero]
  exact (toConfig_ofConfig V (current a hG V)).symm.eqOnInterior_ofCurrent a hG

omit [NeZero N] in
/-- A simultaneous transform carries the pair of the base to that of the transformed base
at interior bonds (Core `lem:base-current`(ii), `eq:current-covariance`). -/
theorem PairOn.eqOnInterior_basePair_gauge (a : ℂ) (hG : G.LieInput) (p : PairOn N Z)
    (B : Form1 N n) (u : Site n → G.carrier) :
    ((p.gauge fun x ↦ (u x : GLN)).basePair a hG (AdF1 (fun x ↦ (u x : GLN)) B)).EqOnInterior
      ((p.basePair a hG B).gauge fun x ↦ (u x : GLN)) := by
  let v := fun x ↦ (u x : GLN)
  have hv : -AdF1 v B = AdF1 v (-B) := by
    funext μ x
    simp [AdF1, Ad_neg]
  unfold basePair base
  rw [← ofCurrent_gauge_of_mem_carrier a hG _ (u := v) (fun x ↦ (u x).2),
    ← DirectAction.expMul_gauge', hv]
  exact ((p.eqOnBondsIn_toConfig_gauge v).expMul a _).eqOnInterior_ofCurrent a hG

end Base

/-- The content of Core `def:evaluation-pairs`(i),(ii) needed from the parameter classes in
`lem:base-current`(ii).  At interior bonds the second entries are the currents of the indicated
configurations.  The field of the move is zero in both cases. -/
structure ConstructionClasses.HasRootCurrents (𝓚 : ConstructionClasses C G)
    (P : PairSpaceParams N C G) : Prop where
  /-- First representatives of minimisers. -/
  minimiser : ∀ {Ω j X} {q : PairOn N X} {U}, (q, U) ∈ 𝓚.minimiser Ω j X →
    q.EqOnInterior (q.basePair (C.spacing 0) P.setting.hG 0)
  /-- Configurations of a chain, before restriction to the domain of the term. -/
  chain : ∀ {Ω n Y q₀ U₀ B X} {q : PairOn N X} {U}, (q, U) ∈ 𝓚.chain Ω n Y q₀ U₀ B X →
    q.EqOnInterior (q.basePair (C.spacing 0) P.setting.hG 0)

/-- Restricting the classes preserves the condition of `lem:base-current`(ii) on the second
entries of the roots. Only the inclusions of the minimiser and chain classes are used. -/
theorem ConstructionClasses.HasRootCurrents.mono {𝓚 𝓚' : ConstructionClasses C G}
    (h : 𝓚.HasRootCurrents P) (hle : 𝓚' ≤ 𝓚) : 𝓚'.HasRootCurrents P := by
  obtain ⟨hm, hc, _⟩ := ConstructionClasses.le_def.mp hle
  exact ⟨fun hq ↦ h.minimiser (hm _ _ _ hq), fun hq ↦ h.chain (hc _ _ _ _ _ _ _ hq)⟩

variable {q : PairOn N X} {U : SupportField G X} {𝔄 : Form1 N C.size}
  {q' : PairOn N Y} {U' : SupportField G Y} {𝔄' : Form1 N C.size}
  {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G}
  {o : ℕ∞} {κ : ConstructionKind}

/-- **Covariance of (E4) for the base** under simultaneous `G`-transforms
(Core `lem:base-current`(ii), `def:evaluation-pairs`(i)). -/
theorem HasBaseCurrentConditions.gauge (h : HasBaseCurrentConditions P Ω bd j q U 𝔄)
    (hj : j ≤ C.k) (u : Site C.size → G.carrier) :
    HasBaseCurrentConditions P Ω bd j (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)
      (AdF1 (fun x ↦ (u x : GLN)) 𝔄) := by
  obtain ⟨F, hF, hs⟩ := h
  have hU := (SupportField.eqOnBondsIn_extend_gauge U u).symm
  refine HasLayerDivergenceConditions.congr ?_
    (q.eqOnInterior_basePair_gauge _ P.setting.hG 𝔄 u).2
  exact ⟨_, (hF.gauge fun x _ ↦ (u x).2).congr hU, fun m hm ↦
    ((hs m hm).gauge fun x _ ↦ G.unitary _ (u x).2).congr hU (hm.trans hj)⟩

/-- **Restriction of the base current** (Core `lem:base-current`(i),(ii)).  Recomputing the
current after restriction gives the same second entry on the interior bonds. -/
theorem HasBaseCurrentConditions.restrict (h : HasBaseCurrentConditions P Ω' bd g q' U' 𝔄')
    (hd : bd = R.scaledBounds P.β g ∨ bd = R.plusBounds P.β g)
    (hR : R.IsValidForBaseCurrent P.β C.L g)
    (hXY : X ⊆ Y) (hjg : j ≤ g) (hj : j ≤ C.k) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) :
    HasBaseCurrentConditions P Ω (if j < g then R.scaledBounds P.β j else bd) j
      (q'.restrict hXY) (SupportField.restrict X (U'.extend 1)) 𝔄' :=
  (HasLayerDivergenceConditions.restrict (P := P) (U := U') h hd hR hXY hjg hj hΩ).congr
    (((q'.toConfig_restrict hXY).expMul (C.spacing 0) (-𝔄')).eqOnInterior_ofCurrent
      _ P.setting.hG).2

/-! ### Induction on the formation -/

namespace IsConstructionPair

-- Keep the stronger alternatives through a simultaneous transform. A root still reads its
-- current, (iv) and (v) require it separately, and a move already has the smaller bound.
private theorem baseCurrentCases (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k) :
    HasBaseCurrentConditions P Ω (R.plusBounds P.β j) j q U 𝔄 ∧
      (q.EqOnInterior (q.basePair (C.spacing 0) P.setting.hG 𝔄) ∨ κ.ReadsBaseCurrent ∨
        HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j q U 𝔄) := by
  induction h with
  | @trivial Ω j X hXD hj =>
    have he := PairOn.eqOnInterior_basePair_ofCurrent (Z := X) (C.spacing 0) P.setting.hG 1
    rw [PairOn.ofCurrent_one] at he
    have ht : IsConstructionPair P D R 𝓚 ⊤ .minimiser Ω j X PairOn.trivial 1 0 := .trivial hXD hj
    exact ⟨ht.hasExplicitConditions.hasLayerDivergenceConditions.congr he.symm.2, .inl he⟩
  | minimiser _ _ hr he =>
    have eq := hc.minimiser hr
    exact ⟨he.hasLayerDivergenceConditions.congr eq.symm.2, .inl eq⟩
  | chain _ _ _ hr hXY h _ =>
    have eq := (hc.chain hr).restrict_basePair hXY
    exact ⟨h.explicit.hasLayerDivergenceConditions.congr eq.symm.2, .inl eq⟩
  | @step _ _ κ _ _ _ i _ _ _ _ _ _ _ _ A ψ hp hXY hs h ih =>
    by_cases hκ : κ.ReadsBaseCurrent
    · exact ⟨h.base hκ, .inr (.inl hκ)⟩
    · cases hs with
      | freeField => exact (hκ (.inl rfl)).elim
      | twisted => exact (hκ (.inr rfl)).elim
      | moved hm =>
        have hlt := Nat.lt_succ_of_le h.le
        have hb := ih.1.restrict (.inr rfl) (hR.mono (Nat.cast_le.mpr hp.le_k)) hXY
          hlt.le (hlt.le.trans hp.le_k) h.label
        rw [ite_eq_left hlt] at hb
        have hs := hb.of_isMoveFieldProduct (PairOn.IsStep.moved (𝓚 := 𝓚) (κ' := κ) hm).U_eq
          h.field.product
        exact ⟨hs.mono (EvaluationRadii.scaledBounds_leUpTo_plusBounds P.β_pos.le P.β_lt_one.le),
          .inr (.inr hs)⟩
  | gauge h u ih =>
    refine ⟨ih.1.gauge h.le_k u, ?_⟩
    rcases ih.2 with he | hr | hs
    · exact .inl ((he.gauge _).trans (PairOn.eqOnInterior_basePair_gauge _ _ _ _ u).symm)
    · exact .inr (.inl hr)
    · exact .inr (.inr (hs.gauge h.le_k u))

/-- **The current of the base in the large set** (Core `lem:base-current`(ii)). -/
theorem hasBaseCurrentConditions (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k) :
    HasBaseCurrentConditions P Ω (R.plusBounds P.β j) j q U 𝔄 :=
  (h.baseCurrentCases hc hR).1

/-- **The current of the base in the small set** (Core `lem:base-current`(ii)), for the same
formation as in the witness to membership of `scaledConstructionPairs`. -/
theorem hasBaseCurrentConditions_scaled (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄)
    (hs : HasScaledConditions P Ω R κ j q U 𝔄) (hc : 𝓚.HasRootCurrents P)
    (hR : R.IsValidForBaseCurrent P.β C.L C.k) :
    HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j q U 𝔄 := by
  rcases (h.baseCurrentCases hc hR).2 with he | hr | hb
  · exact hs.1.hasLayerDivergenceConditions.congr he.symm.2
  · exact hs.2 hr
  · exact hb

end IsConstructionPair

/-- **Base-current criterion for membership with unspecified formation** (Core
`lem:base-current`(ii),(iii)). The explicit conditions and the current bound must hold for
one and the same witness. -/
theorem mem_scaledConstructionPairs_iff_exists_baseCurrent (hc : 𝓚.HasRootCurrents P)
    (hR : R.IsValidForBaseCurrent P.β C.L C.k) :
    q ∈ scaledConstructionPairs P D R 𝓚 Ω j X ↔ ∃ o κ U 𝔄,
      IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄 ∧
      HasExplicitConditions P Ω (R.scaledBounds P.β j) j q U ∧
      HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j q U 𝔄 := by
  constructor
  · rintro ⟨o, κ, U, 𝔄, h, hs⟩
    exact ⟨o, κ, U, 𝔄, h, hs.1, h.hasBaseCurrentConditions_scaled hs hc hR⟩
  · rintro ⟨o, κ, U, 𝔄, h, he, hb⟩
    exact ⟨o, κ, U, 𝔄, h, he, fun _ ↦ hb⟩

/-! ### Formations of the kinds (iii), (iv) and (v)

Core `lem:base-current`(iii) concerns the kinds (iv) and (v).  The statements hold for a moved pair
as well: it is formed over a pair of a coarser scale, and asks no condition of its base. -/

namespace PairOn.IsStep

variable {κ' : ConstructionKind} {i : ℕ} {A : Form1 N C.size} {ψ : Form0 N C.size}

/-- A pair of a step which is formed over a pair of its own scale is of the kind (iv) or (v). -/
theorem readsBaseCurrent {p : PairOn N X} (hf : p.IsStep P R 𝓚 κ' i U A ψ g κ q) (hg : g ≤ i) :
    κ.ReadsBaseCurrent := by
  cases hf
  · omega
  · exact .inl rfl
  · exact .inr rfl

variable {hXY : X ⊆ Y}
  (hf : (q'.restrict hXY).IsStep P R 𝓚 κ' i (SupportField.restrict X (U'.extend 1)) A ψ g κ q)
  (hp : IsConstructionPair P D R 𝓚 o κ' Ω' g Y q' U' 𝔄')
  (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k)
  (hji : j ≤ i) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hXD : X ∈ D j)
  (h𝔄 : IsLogMoveField (C.spacing 0) X A 𝔄' 𝔄)

include hf hp hc hR hji hΩ hXD h𝔄

/-- **The large set, with the prescribed formation** (Core `lem:base-current`(iii)).
The last constructor needs no further hypothesis on the base. -/
theorem isConstructionPair
    (he : HasExplicitConditions P Ω (R.plusBounds P.β j) j q
      (SupportField.restrict X (U'.extend 1))) :
    IsConstructionPair P D R 𝓚 o κ Ω j X q (SupportField.restrict X (U'.extend 1)) 𝔄 := by
  have hjg := hji.trans hf.le
  have hb := (hp.hasBaseCurrentConditions hc hR).restrict (.inr rfl)
    (hR.mono (Nat.cast_le.mpr hp.le_k)) hXY hjg (hjg.trans hp.le_k) hΩ
  refine .step A ψ hp hXY hf ⟨⟨hji, hΩ, hXD, he⟩, h𝔄, fun _ ↦ ?_⟩
  apply HasBaseCurrentConditions.of_isMoveFieldProduct _ hf.U_eq h𝔄.product
  rcases hjg.lt_or_eq with hlt | rfl
  · rw [ite_eq_left hlt] at hb
    exact hb.mono (EvaluationRadii.scaledBounds_leUpTo_plusBounds P.β_pos.le P.β_lt_one.le)
  · simpa using hb

/-- **Membership of the large set** for the three kinds (Core `lem:base-current`(iii)). -/
theorem mem_constructionPairs_of_plusBounds
    (he : HasExplicitConditions P Ω (R.plusBounds P.β j) j q
      (SupportField.restrict X (U'.extend 1))) :
    q ∈ constructionPairs P D R 𝓚 Ω j X :=
  ⟨o, κ, _, 𝔄, hf.isConstructionPair hp hc hR hji hΩ hXD h𝔄 he⟩

variable (he : HasExplicitConditions P Ω (R.scaledBounds P.β j) j q
  (SupportField.restrict X (U'.extend 1)))

include he

/-- **The small set, with the prescribed formation** (Core `lem:base-current`(iii)).
Only at equal scales must one check the current of the restricted parent base. The left side
retains the witnesses of `mem_scaledConstructionPairs`, since a different formation of the same
pair can have a different base. -/
theorem scaled_iff :
    (IsConstructionPair P D R 𝓚 o κ Ω j X q (SupportField.restrict X (U'.extend 1)) 𝔄 ∧
      HasScaledConditions P Ω R κ j q (SupportField.restrict X (U'.extend 1)) 𝔄) ↔
      (j = g → HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j (q'.restrict hXY)
        (SupportField.restrict X (U'.extend 1)) 𝔄') := by
  constructor
  · rintro ⟨_, _, hb⟩ hjg
    have hbase := PairOn.eqOnBondsIn_base hf.U_eq h𝔄.product
    exact HasLayerDivergenceConditions.congr (P := P) (U := SupportField.restrict X (U'.extend 1))
      (hb (hf.readsBaseCurrent (hjg ▸ hji))) (hbase.symm.eqOnInterior_ofCurrent _ P.setting.hG).2
  · intro h
    refine ⟨hf.isConstructionPair hp hc hR hji hΩ hXD h𝔄 he.plusBounds_of_scaledBounds,
      he, fun _ ↦ HasBaseCurrentConditions.of_isMoveFieldProduct ?_ hf.U_eq h𝔄.product⟩
    rcases (hji.trans hf.le).lt_or_eq with hlt | heq
    · have hb := (hp.hasBaseCurrentConditions hc hR).restrict (.inr rfl)
        (hR.mono (Nat.cast_le.mpr hp.le_k)) hXY hlt.le (hlt.le.trans hp.le_k) hΩ
      rwa [ite_eq_left hlt] at hb
    · exact h heq

/-- **Membership of the small set** (Core `lem:base-current`(iii)). At a strictly finer
scale it is automatic. At the same scale one may either use a scaled parent formation or
check (E4) just on `X`. -/
theorem mem_scaledConstructionPairs_of_scaledBounds
    (hs : j < g ∨ HasScaledConditions P Ω' R κ' g q' U' 𝔄' ∨
      HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j (q'.restrict hXY)
        (SupportField.restrict X (U'.extend 1)) 𝔄') :
    q ∈ scaledConstructionPairs P D R 𝓚 Ω j X := by
  refine ⟨o, κ, _, 𝔄, (hf.scaled_iff hp hc hR hji hΩ hXD h𝔄 he).2 fun e ↦ ?_⟩
  rcases hs with hlt | hs | hb
  · exact (hlt.ne e).elim
  · subst g
    simpa using (hp.hasBaseCurrentConditions_scaled hs hc hR).restrict (.inl rfl)
      (hR.mono (Nat.cast_le.mpr hp.le_k)) hXY le_rfl hp.le_k hΩ
  · exact hb

omit h𝔄 he

variable {β₀ c : ℝ} (hF : R.IsValidForFactorField β₀ c C.k)
include hF

/-- Core `lem:base-current`(iii) with the logarithm supplied by `lem:factor-field`(ii)
on the bonds of `X`, for a move, free field or twist. -/
theorem isConstructionPair_of_isValidForFactorField
    (he : HasExplicitConditions P Ω (R.plusBounds P.β j) j q
      (SupportField.restrict X (U'.extend 1))) :
    IsConstructionPair P D R 𝓚 o κ Ω j X q (SupportField.restrict X (U'.extend 1))
      (movedFormOn (C.spacing 0) X A 𝔄') :=
  hf.isConstructionPair hp hc hR hji hΩ hXD
    (hp.isLogMoveField_movedFormOn_of_isValidForFactorField hF hf) he

/-- Large-set membership without a choice of logarithm (Core `lem:base-current`(iii)). -/
theorem mem_constructionPairs_of_isValidForFactorField
    (he : HasExplicitConditions P Ω (R.plusBounds P.β j) j q
      (SupportField.restrict X (U'.extend 1))) :
    q ∈ constructionPairs P D R 𝓚 Ω j X :=
  ⟨o, κ, _, _, hf.isConstructionPair_of_isValidForFactorField hp hc hR hji hΩ hXD hF he⟩

include he

/-- The small-set criterion of Core `lem:base-current`(iii) for the canonical logarithm.
At equal scales the parent base still needs (E4) on `X`. -/
theorem scaled_iff_of_isValidForFactorField :
    (IsConstructionPair P D R 𝓚 o κ Ω j X q (SupportField.restrict X (U'.extend 1))
        (movedFormOn (C.spacing 0) X A 𝔄') ∧
      HasScaledConditions P Ω R κ j q (SupportField.restrict X (U'.extend 1))
        (movedFormOn (C.spacing 0) X A 𝔄')) ↔
      (j = g → HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j (q'.restrict hXY)
        (SupportField.restrict X (U'.extend 1)) 𝔄') :=
  hf.scaled_iff hp hc hR hji hΩ hXD
    (hp.isLogMoveField_movedFormOn_of_isValidForFactorField hF hf) he

/-- Small-set membership without a choice of logarithm (Core `lem:base-current`(iii)). -/
theorem mem_scaledConstructionPairs_of_isValidForFactorField
    (hs : j < g ∨ HasScaledConditions P Ω' R κ' g q' U' 𝔄' ∨
      HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j (q'.restrict hXY)
        (SupportField.restrict X (U'.extend 1)) 𝔄') :
    q ∈ scaledConstructionPairs P D R 𝓚 Ω j X :=
  hf.mem_scaledConstructionPairs_of_scaledBounds hp hc hR hji hΩ hXD
    (hp.isLogMoveField_movedFormOn_of_isValidForFactorField hF hf) he hs

end PairOn.IsStep

end CoreLean.WilsonLoop
