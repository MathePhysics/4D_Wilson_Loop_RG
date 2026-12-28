module

public import CoreLean.WilsonLoop.Core.ConstructionRealPoint
public import CoreLean.WilsonLoop.Core.ConstructionPairRestrict

/-!
# Membership of the real point of a pair

## Main statements

* `HasExplicitConditions.restrict_of_layerBounds` transfers (E1), (E3), (E4) to a
  nested label, taking (E2) from the gauge field on the new domain.
* `HasRealPoint.realPoint` and `IsConstructionPair.exists_realPoint` give the reality,
  gauge field and membership assertions of Core `lem:real-point`.

## Implementation notes

The induction keeps the bounds for every further restriction. A free field can erase
the second entry, so we retain (E4) for the base separately. At a minimiser the real
configuration is the gauge field. At a chain the least order determines the bounds.
That the pairs of a family have one real point is `IsConstructionFamily.hasRealPoint`
(`Core/ConstructionFamilies.lean`).

## References

Core `lem:real-point`, `def:evaluation-pairs`, `prop:membership-step`, `lem:base-current`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {R : EvaluationRadii} {β : ℝ} {g j l m : ℕ} {bd bd' : LayerBounds}

-- The first power of the spacing suffices for both radii, including a layer drop
-- at equal scales. The same-layer case uses the room of eq:layer-factor-plus.
private theorem layer_radius_le (hβ : 0 ≤ β) (hR : R.IsValidForBaseCurrent β C.L)
    {ρ : ℕ → ℝ} (hp : ∀ i, 0 < ρ i) (hg : RadiusGrowth ρ)
    (hl : l ≤ j) (hlm : l ≤ m) (hlt : j < g ∨ l < m) :
    C.spacing l / C.spacing m * (layerFactorPlus R.θ β g m * ρ m) ≤
      R.θ * layerFactor β j l * ρ l := by
  have hθ := R.θ_pos
  have hb := hR.β_le
  rcases hlm.eq_or_lt with rfl | h
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    rw [div_self (C.spacing_pos l).ne', one_mul]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
      (layer_sum_le R.half_le_θ R.θ_lt_one.le hβ hb hl (show j ≤ n by omega)).1) (hp l).le
  have hL : (11 : ℝ) ≤ C.L := by exact_mod_cast hR.eleven_le_L
  have hf := layerFactorPlus_le_one hθ.le R.θ_lt_one.le hβ (by linarith) g m
  have hlow : 1 / 4 ≤ R.θ * layerFactor β j l := by
    have hf' : 3 / 4 ≤ layerFactor β j l := by
      unfold layerFactor
      linarith [mul_nonneg hβ (show 0 ≤ (2⁻¹ : ℝ) ^ (j - l) by positivity)]
    nlinarith [R.half_le_θ]
  rw [C.spacing_div_spacing_eq_inv_pow h.le, inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_of_le_one_left (hp m).le hf).trans ((hg l m h).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hp l).le
  have hpow : (3 : ℝ) * 2 ^ (m - l) ≤ (C.L : ℝ) ^ (m - l) := by
    have h3 : (3 : ℝ) ≤ 3 ^ (m - l) := le_self_pow₀ (by norm_num) (by omega)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  linarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ (C.L : ℝ) ^ (m - l) by positivity)]

private theorem change_layer (hβ : 0 ≤ β) (hR : R.IsValidForBaseCurrent β C.L)
    (h₁ : RadiusGrowth R.ρ₁) (hd : bd = R.scaledBounds β g ∨ bd = R.plusBounds β g)
    (hle : (if j < g then R.scaledBounds β j else bd).LeUpTo j bd')
    (hj : j ≤ g) (hl : l ≤ j) (hlm : l ≤ m) (hm : m ≤ g) :
    (C.spacing l / C.spacing m) ^ 2 * bd.plaq m ≤ bd'.plaq l ∧
      C.spacing l / C.spacing m * bd.form m ≤ bd'.form l ∧
      (C.spacing l / C.spacing m) ^ 2 * bd.form m ≤ bd'.form l := by
  have hpos := C.spacing_pos l
  have hpos' := C.spacing_pos m
  have hsq : (C.spacing l / C.spacing m) ^ 2 ≤ C.spacing l / C.spacing m :=
    pow_le_of_le_one (by positivity) ((div_le_one hpos').2 (C.spacing_monotone hlm)) two_ne_zero
  by_cases hlt : j < g ∨ l < m
  · have hb : bd.LeUpTo g (R.plusBounds β g) := by
      rcases hd with rfl | rfl
      · exact EvaluationRadii.scaledBounds_leUpTo_plusBounds hβ (by linarith [hR.β_le])
      · exact fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hs : (R.scaledBounds β j).LeUpTo j bd' := by
      by_cases hjg : j < g
      · rwa [ite_eq_left hjg] at hle
      rw [ite_eq_right hjg] at hle
      have : j = g := by omega
      subst g
      rcases hd with rfl | rfl
      · exact hle
      · intro i hi
        obtain ⟨a, b, c, d⟩ := EvaluationRadii.scaledBounds_leUpTo_plusBounds
          (R := R) hβ (by linarith [hR.β_le]) (j := j) i hi
        obtain ⟨a', b', c', d'⟩ := hle i hi
        exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩
    have hn := R.nonnegUpTo_plusBounds hβ (by linarith [hR.β_le]) (j := g) m hm
    have hf := (layer_radius_le hβ hR R.ρ₁_pos h₁ hl hlm hlt).trans (hs l hl).2.2.2
    exact ⟨(mul_le_mul_of_nonneg_left (hb m hm).1 (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hsq hn.1).trans
        ((layer_radius_le hβ hR R.ρ₀_pos hR.growth₀ hl hlm hlt).trans (hs l hl).1)),
      (mul_le_mul_of_nonneg_left (hb m hm).2.2.2 (by positivity)).trans hf,
      (mul_le_mul_of_nonneg_left (hb m hm).2.2.2 (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hsq hn.2.2.2).trans hf)⟩
  obtain rfl : l = m := by omega
  rw [ite_eq_right (by omega : ¬ j < g)] at hle
  rw [div_self hpos.ne', one_pow, one_mul, one_mul]
  exact ⟨(hle l hl).1, (hle l hl).2.2.2, (hle l hl).2.2.2⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {Ω Ω' : ℕ → Finset (Site C.size)} {X Y : Finset (Site C.size)}
  {q p : PairOn N X} {U : SupportField G X} {p' : PairOn N Y} {U' : SupportField G Y}

/-- Core `lem:real-point`, restriction after a chain. The zero-move estimates of
`prop:membership-step` also apply at equal scales when the nested label drops a layer.
The target gauges (E2) and the gauge plaquettes come from any pair with the same gauge
field. The remaining bounds come from the parent with the same factors at equal scales,
and even the smaller factors at a strictly finer scale. -/
theorem HasExplicitConditions.restrict_of_layerBounds
    (h : HasExplicitConditions P Ω' bd g p' U')
    (hR : R.IsValidForBaseCurrent P.β C.L) (h₁ : RadiusGrowth R.ρ₁)
    (hd : bd = R.scaledBounds P.β g ∨ bd = R.plusBounds P.β g)
    (hXY : X ⊆ Y) (hj : j ≤ g) (hg : g ≤ C.k) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i)
    (hle : (if j < g then R.scaledBounds P.β j else bd).LeUpTo j bd')
    (he : HasExplicitConditions P Ω bd' j q (SupportField.restrict X (U'.extend 1))) :
    HasExplicitConditions P Ω bd' j (p'.restrict hXY) (SupportField.restrict X (U'.extend 1)) := by
  obtain ⟨F, hF, hs⟩ := (h.hasLayerDivergenceConditions.restrict hd hR hXY hj
    (hj.trans hg) hΩ).mono hle
  obtain ⟨A, _, hA⟩ := h
  obtain ⟨_, _, ht⟩ := he
  have ha := hA.restrict hXY hg
  refine ⟨A, F, { ht with
    eq := ha.eq
    forms := hF
    J_mem := ha.J_mem
    size := hs
    form_mem := ha.form_mem
    plaq_pair_le := ?_
    form_le := ?_
    grad_le := ?_ }⟩
  · intro l hl x μ ν hμ hp hx
    obtain ⟨m, hlm, hm, hx'⟩ := exists_mem_layerOf_of_subset Subset.rfl hj hΩ hl hx
    have hb := (change_layer P.β_pos.le hR h₁ hd hle hj hl hlm hm).1
    refine (ha.plaq_pair_le m hm x μ ν hμ hp hx').trans ?_
    have e : C.spacing 0 / C.spacing m =
        C.spacing l / C.spacing m * (C.spacing 0 / C.spacing l) := by
      rw [div_mul_div_comm, mul_comm (C.spacing l), mul_div_mul_right _ _ (C.spacing_pos l).ne']
    rw [e, mul_pow, ← mul_assoc, mul_comm (bd.plaq m)]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  · intro l hl b hB hx
    obtain ⟨m, hlm, hm, hx'⟩ := exists_mem_layerOf_of_subset Subset.rfl hj hΩ hl hx
    have hb := (change_layer P.β_pos.le hR h₁ hd hle hj hl hlm hm).2.1
    have key := (mul_le_mul_of_nonneg_left (ha.form_le m hm b hB hx')
      (div_nonneg (C.spacing_pos l).le (C.spacing_pos m).le)).trans hb
    rwa [← mul_assoc, div_mul_cancel₀ _ (C.spacing_pos m).ne'] at key
  · intro l hl x hx μ ν hp
    obtain ⟨m, hlm, hm, hx'⟩ := exists_mem_layerOf_of_subset Subset.rfl hj hΩ hl hx
    have hb := (change_layer P.β_pos.le hR h₁ hd hle hj hl hlm hm).2.2
    have key := (mul_le_mul_of_nonneg_left (ha.grad_le m hm x hx' μ ν hp)
      (sq_nonneg _)).trans hb
    rwa [← mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (C.spacing_pos m).ne')] at key

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {o : ℕ∞} {κ : ConstructionKind} {𝓚 : ConstructionClasses C G}
  {D : ℕ → Set (Finset (Site C.size))} {𝓡 : 𝓚.RealRoots} {𝔄 : Form1 N C.size}

-- The last root controls every later reading. The test pair supplies (E2), and in
-- the minimiser case also (E1). Keep the base current even if the second entry vanishes.
private def Fits (P : PairSpaceParams N C G) (R : EvaluationRadii) (o : ℕ∞)
    (Ω' : ℕ → Finset (Site C.size)) (g : ℕ) {Y : Finset (Site C.size)}
    (p' : PairOn N Y) (U' : SupportField G Y) : Prop :=
  ∀ ⦃j X Ω bd⦄ ⦃q : PairOn N X⦄ (hXY : X ⊆ Y), j ≤ g → (∀ i ≤ j, Ω i ⊆ Ω' i) →
    (bd = R.plusBounds P.β j ∨ bd = R.scaledBounds P.β j ∧ (j : ℕ∞) < o) →
    HasExplicitConditions P Ω bd j q (SupportField.restrict X (U'.extend 1)) →
    HasExplicitConditions P Ω bd j (p'.restrict hXY) (SupportField.restrict X (U'.extend 1)) ∧
      HasBaseCurrentConditions P Ω bd j (p'.restrict hXY) (SupportField.restrict X (U'.extend 1)) 0

omit [NeZero N] in
private theorem ad_zero (u : Site C.size → G.carrier) :
    AdF1 (fun x ↦ (u x : GLN)) (0 : Form1 N C.size) = 0 := by
  funext μ x
  simp [AdF1, Ad]

namespace Fits

private theorem here (h : Fits P R o Ω j p U)
    (hd : bd = R.plusBounds P.β j ∨ bd = R.scaledBounds P.β j ∧ (j : ℕ∞) < o)
    (he : HasExplicitConditions P Ω bd j q U) :
    HasExplicitConditions P Ω bd j p U ∧ HasBaseCurrentConditions P Ω bd j p U 0 := by
  have e := SupportField.restrict_extend 1 U
  have := h Subset.rfl le_rfl (fun _ _ ↦ Subset.rfl) hd (e.symm ▸ he)
  rwa [e] at this

private theorem restrict (h : Fits P R o Ω' g p' U') (hXY : X ⊆ Y)
    (hj : j ≤ g) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) :
    Fits P R o Ω j (p'.restrict hXY) (SupportField.restrict X (U'.extend 1)) := by
  intro k Z Ξ b q hZ hk hΞ hd he
  rw [SupportField.restrict_restrict_extend hZ] at he ⊢
  exact h (hZ.trans hXY) (hk.trans hj) (fun i hi ↦ (hΞ i hi).trans (hΩ i (hi.trans hk))) hd he

private theorem zero (h : Fits P R o Ω j p U) : Fits P R o Ω j ⟨p.U, 0⟩ U := by
  intro k Z Ξ b q hZ hk hΞ hd he
  obtain ⟨⟨A, _, ha⟩, hb⟩ := h hZ hk hΞ hd he
  have hn : b.NonnegUpTo k := by
    rcases hd with rfl | ⟨rfl, _⟩
    · exact R.nonnegUpTo_plusBounds P.β_pos.le P.β_lt_one.le
    · exact R.nonnegUpTo_scaledBounds P.β_lt_one.le
  exact ⟨⟨A, 0, { ha with
    forms := SecondEntryForms.isFormOf_zero _ _ _ _
    J_mem := fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
    size := fun i hi ↦ .zero _ _ _ _ _ (hn i hi).2.1 }⟩, hb⟩

private theorem gauge (h : Fits P R o Ω j p U) (hj : j ≤ C.k) (u : Site C.size → G.carrier) :
    Fits P R o Ω j (p.gauge fun x ↦ (u x : GLN)) (U.gauge u) := by
  intro k Z Ξ b q hZ hk hΞ hd he
  rw [SupportField.restrict_gauge_extend hZ] at he ⊢
  have hk' := hk.trans hj
  have hi := he.gauge hk' u⁻¹
  rw [SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one] at hi
  obtain ⟨ha, hb⟩ := h hZ hk hΞ hd hi
  exact ⟨ha.gauge hk' u, ad_zero u ▸ hb.gauge hk' u⟩

private theorem scaled_le
    (hd : bd = R.plusBounds P.β j ∨ bd = R.scaledBounds P.β j ∧ (j : ℕ∞) < o) :
    (R.scaledBounds P.β j).LeUpTo j bd := by
  rcases hd with rfl | ⟨rfl, _⟩
  · exact EvaluationRadii.scaledBounds_leUpTo_plusBounds P.β_pos.le P.β_lt_one.le
  · exact fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem minimiser (hR : R.IsValidForBaseCurrent P.β C.L) (hg : g ≤ C.k)
    (hp : p'.IsReal G) (hu : ∀ b, p'.U b = (U' b : GLN))
    (hc : p'.EqOnInterior (p'.basePair (C.spacing 0) P.setting.hG 0))
    (hJ : HasLayerDivergenceConditions P Ω' (R.scaledBounds P.β g) g U' p'.J) :
    Fits P R ⊤ Ω' g p' U' := by
  intro j X Ω bd q hX hj hΩ hd he
  have hle := scaled_le (P := P) hd
  have hb := hJ.restrict (.inl rfl) hR hX hj (hj.trans hg) hΩ
  have hJ' : HasLayerDivergenceConditions P Ω bd j (SupportField.restrict X (U'.extend 1))
      (p'.restrict hX).J := by
    rcases hj.lt_or_eq with hlt | rfl
    · rw [ite_eq_left hlt] at hb
      exact hb.mono hle
    · rw [ite_eq_right (lt_irrefl _)] at hb
      exact hb.mono hle
  refine ⟨?_, hJ'.congr (hc.restrict_basePair hX).symm.2⟩
  obtain ⟨_, _, ht⟩ := he
  obtain ⟨F, hf, hs⟩ := hJ'
  have h0 (m) (hm : m ≤ j) := (R.nonnegUpTo_scaledBounds P.β_lt_one.le m hm).2.2.2.trans
    (hle m hm).2.2.2
  have eq (b : bondsIn X) : (p'.restrict hX).U b =
      (SupportField.restrict X (U'.extend 1) b : GLN) := by
    rw [PairOn.restrict_U, hu]
    exact (SupportField.toConfig_extend_of_mem U' (bondsIn_mono hX b.2)).symm
  have heq : EqOnBondsIn X (p'.restrict hX).toConfig
      ((SupportField.restrict X (U'.extend 1)).extend 1).toConfig := by
    intro b hb
    rw [PairOn.toConfig_of_mem _ hb, eq, SupportField.toConfig_extend_of_mem _ hb]
  refine ⟨0, F, { ht with
    eq := fun b ↦ by simpa using eq b
    forms := hf
    J_mem := fun b ↦ GaugeGroup.lie_subset_lieC ((hp.restrict hX) b).2
    plaq_pair_le := ?_
    size := hs
    form_mem := fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
    form_le := fun m hm _ _ _ ↦ by simpa using h0 m hm
    grad_le := fun m hm _ _ _ _ _ ↦ by simpa [Dfw, Ad] using h0 m hm }⟩
  intro m hm x μ ν hμ hx hx'
  rw [plaq_congr_of_bondsIn heq hx]
  exact ht.plaq_le m hm x μ ν hμ hx hx'

private theorem chain {n : ℕ} (hR : R.IsValidForBaseCurrent P.β C.L) (h₁ : RadiusGrowth R.ρ₁)
    (hg : g ≤ C.k) (hc : p'.EqOnInterior (p'.basePair (C.spacing 0) P.setting.hG 0))
    (ha : HasExplicitConditions P Ω' (if g < n then R.scaledBounds P.β g else R.plusBounds P.β g)
      g p' U') : Fits P R n Ω' g p' U' := by
  intro j X Ω bd q hX hj hΩ hd he
  have hb : HasExplicitConditions P Ω bd j (p'.restrict hX)
      (SupportField.restrict X (U'.extend 1)) := by
    refine ha.restrict_of_layerBounds hR h₁ (by split <;> simp) hX hj hg hΩ ?_ he
    rcases hj.lt_or_eq with hlt | rfl
    · rw [ite_eq_left hlt]
      exact scaled_le (P := P) hd
    rw [ite_eq_right (lt_irrefl _)]
    split
    · exact scaled_le (P := P) hd
    · rename_i hge
      rcases hd with rfl | ⟨_, ho⟩
      · exact fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
      · exact (hge (by exact_mod_cast ho)).elim
  exact ⟨hb, hb.hasLayerDivergenceConditions.congr (hc.restrict_basePair hX).symm.2⟩

end Fits

/-- The pair of the identity twist, Core `def:evaluation-pairs`(v). -/
private theorem twisted_zero (hp : IsConstructionPair P D R 𝓚 o κ Ω' g Y p' U' 0)
    (hk : κ ≠ .twisted) (hj : j ≤ g) (hX : X ⊆ Y) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) (hd : X ∈ D j)
    (hl : 0 ∈ 𝓚.twist g X (SupportField.restrict X (U'.extend 1)))
    (he : HasExplicitConditions P Ω (R.plusBounds P.β j) j (p'.restrict hX)
      (SupportField.restrict X (U'.extend 1)))
    (hb : HasBaseCurrentConditions P Ω (R.plusBounds P.β j) j (p'.restrict hX)
      (SupportField.restrict X (U'.extend 1)) 0) :
    IsConstructionPair P D R 𝓚 o .twisted Ω j X (p'.restrict hX)
      (SupportField.restrict X (U'.extend 1)) 0 := by
  have e : (p'.restrict hX).gauge (fun x ↦ expU (I • (0 : Form0 N C.size) x)) =
      p'.restrict hX := by
    simp only [Pi.zero_apply, smul_zero, expU_zero]
    exact PairOn.gauge_one _
  have key := IsConstructionPair.twisted (Ω := Ω) (𝔄 := 0) 0 0 hp hk hj hX hΩ hd hl
    (fun b ↦ by rw [e]; simp) (fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
    (.zero (R.ρ₂_pos g).le) (isMoveFieldProduct_zero _ _ _) (e.symm ▸ he) (e.symm ▸ hb)
  rwa [e] at key

private theorem Fits.scaled (h : Fits P R o Ω j p U)
    (hs : HasScaledConditions P Ω R κ j q U 𝔄) (ho : (j : ℕ∞) < o) :
    HasScaledConditions P Ω R κ j p U 0 := by
  obtain ⟨he, hb⟩ := h.here (.inr ⟨rfl, ho⟩) hs.1
  exact ⟨he, fun _ ↦ hb⟩

namespace HasRealPoint

variable (h : HasRealPoint P D R 𝓡 o κ Ω j X q U 𝔄 p)
  (hc : 𝓡.Conditions P D R) (hR : R.IsValidForBaseCurrent P.β C.L) (h₁ : RadiusGrowth R.ρ₁)

include h hc hR h₁

private theorem formation :
    p.IsReal G ∧ IsConstructionPair P D R 𝓚 o κ Ω j X p U 0 ∧ Fits P R o Ω j p U := by
  induction h with
  | @trivial Ω j X hd hj =>
    have e := PairOn.eqOnInterior_basePair_ofCurrent (Z := X) (C.spacing 0) P.setting.hG 1
    rw [PairOn.ofCurrent_one] at e
    have hs : HasExplicitConditions P Ω (R.scaledBounds P.β j) j (PairOn.trivial : PairOn N X) 1 :=
      ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩
    exact ⟨PairOn.trivial_isReal, .trivial hd hj, Fits.minimiser hR hj PairOn.trivial_isReal
      (fun _ ↦ rfl) e hs.hasLayerDivergenceConditions⟩
  | minimiser hd hj hr hp he =>
    obtain ⟨hm, hreal, hu, hJ⟩ := (hc.atZero hr hd hj he).2 _ hp
    have hf := Fits.minimiser hR hj hreal hu (hc.minimiser hm) hJ
    exact ⟨hreal, .minimiser hd hj hm (hf.here (.inl rfl) he).1, hf⟩
  | chain h₀ hs ho hj hΩ hr hp hX hd he ih =>
    obtain ⟨hr₀, hmem, hf₀⟩ := ih
    have hs₀ := hf₀.scaled hs ho
    obtain ⟨hm, hreal, ha⟩ := (hc.atOne h₀ hs ho hmem hs₀ hr₀ hj hΩ hr hX hd he).2 _ hp
    have hf := Fits.chain hR h₁ (hj.trans hmem.le_k) ((hc.chain hm).restrict_basePair hX) ha
    exact ⟨hreal.restrict hX, .chain hmem hs₀ ho hj hΩ hm hX hd (hf.here (.inl rfl) he).1, hf⟩
  | moved _ _ _ hi hX hΩ hd _ _ he ih =>
    obtain ⟨hr, hm, hf⟩ := ih
    have hf' := hf.restrict hX (Nat.le_succ_of_le hi) hΩ
    exact ⟨hr.restrict hX, hm.restrict_of_le hi hX hΩ hd (hf'.here (.inl rfl) he).1, hf'⟩
  | freeField _ _ hk hi hX hΩ hd _ _ he _ ih =>
    obtain ⟨hr, hm, hf⟩ := ih
    have hf' := (hf.restrict hX hi hΩ).zero
    obtain ⟨ha, hb⟩ := hf'.here (.inl rfl) he
    exact ⟨fun b ↦ ⟨(hr.restrict hX b).1, G.zero_mem_lie⟩,
      .freeField 0 hm hk hi hX hΩ hd (PairOn.isFreeFieldPair_zero _ P R _ _)
        (isMoveFieldProduct_zero _ _ _) ha hb, hf'⟩
  | twisted _ _ _ hk hi hX hΩ hd hl _ _ _ _ he _ ih =>
    obtain ⟨hr, hm, hf⟩ := ih
    have hf' := hf.restrict hX hi hΩ
    obtain ⟨ha, hb⟩ := hf'.here (.inl rfl) he
    exact ⟨hr.restrict hX, twisted_zero hm hk hi hX hΩ hd (hc.zero_twist hl) ha hb, hf'⟩
  | gauge _ u ih =>
    obtain ⟨hr, hm, hf⟩ := ih
    refine ⟨hr.gauge (fun x ↦ (u x).2), ?_, hf.gauge hm.le_k u⟩
    exact ad_zero u ▸ hm.gauge u

/-- Core `lem:real-point`. The real point is real and in the large set with the very
same gauge field, least order and kind, and with zero field of the move. In the small
set it retains the smaller bounds if no order-`j` chain occurs.

The clause of the lemma that all the pairs of a family of `def:evaluation-pairs` have the same real
point is `IsConstructionFamily.hasRealPoint`, and the lemma for a family is
`IsConstructionFamily.realPoint` (`Core/ConstructionFamilies.lean`): the families
`IsConstructionFamily` have one formation, with the fixed data of the roots. -/
theorem realPoint :
    p.IsReal G ∧ IsConstructionPair P D R 𝓚 o κ Ω j X p U 0 ∧
      (HasScaledConditions P Ω R κ j q U 𝔄 → (j : ℕ∞) < o → HasScaledConditions P Ω R κ j p U 0) :=
  have ⟨hr, hm, hf⟩ := h.formation hc hR h₁
  ⟨hr, hm, hf.scaled⟩

/-- Large-set membership in Core `lem:real-point`. -/
theorem mem_constructionPairs : p ∈ constructionPairs P D R 𝓚 Ω j X :=
  ⟨o, κ, U, 0, (h.realPoint hc hR h₁).2.1⟩

/-- Small-set membership in Core `lem:real-point`, for the given formation. -/
theorem mem_scaledConstructionPairs (hs : HasScaledConditions P Ω R κ j q U 𝔄)
    (ho : (j : ℕ∞) < o) : p ∈ scaledConstructionPairs P D R 𝓚 Ω j X :=
  have ⟨_, hm, hb⟩ := h.realPoint hc hR h₁
  ⟨o, κ, U, 0, hm, hb hs ho⟩

end HasRealPoint

/-- Every formation admits a real point for the specified root correspondence
(Core `lem:real-point`). In kind (ii) the strict order condition on the argument gives
its small-set membership before invoking the chain hypothesis. -/
theorem IsConstructionPair.exists_realPoint (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄)
    (hc : 𝓡.Conditions P D R) (hR : R.IsValidForBaseCurrent P.β C.L) (h₁ : RadiusGrowth R.ρ₁) :
    ∃ p, HasRealPoint P D R 𝓡 o κ Ω j X q U 𝔄 p := by
  induction h with
  | trivial hd hj => exact ⟨_, .trivial hd hj⟩
  | minimiser hd hj hr he =>
    obtain ⟨p, hp⟩ := (hc.atZero hr hd hj he).1
    exact ⟨p, .minimiser hd hj hr hp he⟩
  | chain _ hs ho hj hΩ hr hX hd he ih =>
    obtain ⟨p₀, hp₀⟩ := ih
    obtain ⟨hr₀, hm, hb⟩ := hp₀.realPoint hc hR h₁
    obtain ⟨p, hp⟩ := (hc.atOne hp₀ hs ho hm (hb hs ho) hr₀ hj hΩ hr hX hd he).1
    exact ⟨_, .chain hp₀ hs ho hj hΩ hr hp hX hd he⟩
  | moved A ψ _ hi hX hΩ hd hm ha he ih =>
    obtain ⟨_, hp⟩ := ih
    exact ⟨_, .moved A ψ hp hi hX hΩ hd hm ha he⟩
  | freeField A _ hk hi hX hΩ hd hf ha he hb ih =>
    obtain ⟨_, hp⟩ := ih
    exact ⟨_, .freeField A hp hk hi hX hΩ hd hf ha he hb⟩
  | twisted l A _ hk hi hX hΩ hd hl hU hA hs ha he hb ih =>
    obtain ⟨_, hp⟩ := ih
    exact ⟨_, .twisted l A hp hk hi hX hΩ hd hl hU hA hs ha he hb⟩
  | gauge _ u ih =>
    obtain ⟨_, hp⟩ := ih
    exact ⟨_, hp.gauge u⟩

-- The empty root classes still permit the trivial formation and the free field over it.
private def emptyRoots (C : CubeSystem) (G : GaugeGroup N) :
    (⊥ : ConstructionClasses C G).RealRoots where
  minimiser h := (Set.notMem_empty _ h).elim
  chain h := (Set.notMem_empty _ h).elim

example : (emptyRoots C G).Conditions P D R where
  minimiser h := (Set.notMem_empty _ h).elim
  chain h := (Set.notMem_empty _ h).elim
  atZero h := (Set.notMem_empty _ h).elim
  atOne _ _ _ _ _ _ _ _ h := (Set.notMem_empty _ h).elim
  zero_twist h := (Set.notMem_empty _ h).elim

end CoreLean.WilsonLoop
