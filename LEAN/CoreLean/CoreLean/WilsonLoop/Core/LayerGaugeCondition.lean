module

public import CoreLean.WilsonLoop.Core.StepArgExplicit
public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.StepActRepHolo
public import CoreLean.RegMem5
public import CoreLean.DomainPair1
public import CoreLean.RetainedGaugeTruncation

@[expose] public section

/-!
# The gauges of a configuration which is regular in the layers

Core, `lem:layer-gauge-condition`, the condition (E2). A gauge field whose plaquettes and currents are bounded in the units of the domains `Ω_l`, `l ≤ j`, on a neighbourhood of `X`
has on the cubes of the classes of (E2) which meet `X` the gauges `U^v = e^{ia₀A}` with the bounds of (E2). The core proves it for a critical configuration, through the regularity of
the minimiser; here the bound of the current is a hypothesis (`IsRegularIn`), and the gauge of a box is `prop:landau-variants` in the form `RetainedBoxGaugeTheorem`.

* `exists_gaugeOn_sizedCube`: the gauge on one cube of the side `10Ma_i` to `20Ma_i`, from the bounds within the distance `M₁R₁a_i + a₀` of it in the unit `a_{i-1}`.
* `exists_layerGauges_of_regular`: the condition (E2) for a sequence `Ω`, a scale `j`, and a set `X`.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge WalkLocal LatticePaths BlockHolonomies RetainedVariational RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The gauge condition on a set without sites. -/
theorem HasGaugeOn.of_empty {n : ℕ} {U : Config N n} {D : Set (Fin 4 → ℤ)} (hD : ∀ z, z ∉ D) (a s r : ℝ) : HasGaugeOn G a U D s r :=
  ⟨fun _ => 1, fun _ _ => 0, fun _ z hz => absurd hz (hD z), fun _ _ z hz => absurd hz (hD z)⟩

variable [CompactSpace G.carrier]

/-- **The gauge of a regular gauge field on a cube**: on a union of cubes of `π_i` with a side of `10Ma_i` to `20Ma_i`, for a gauge field whose plaquettes and currents within the distance
`M₁R₁a_i + a₀` of the cube are at most `t` in the unit `a_{i-1}`. -/
theorem exists_gaugeOn_sizedCube (hG : G.LieInput) {L m₁ R₁ : ℕ} (hL3 : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ c₀ Cg : ℝ, 0 < c₀ ∧ 0 ≤ Cg ∧ ∀ (S : SeqDom), S.L = L → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM → 1 ≤ S.k →
      ∀ {i : ℕ}, i ≤ S.k → ∀ {B : CoverBox}, B.IsSizedCube (boxWidth S i) → ∀ {F : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {t : ℝ}, 0 ≤ t →
      (S.L : ℝ) ^ S.mM * t ≤ c₀ → (∀ μ x, U μ x ∈ G.carrier) →
      (∀ w, ∀ y ∈ B.sites, dist (S.ef w) (S.ef (ofs 0 y)) ≤ (R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k i + SequenceAverages.a0 S → w ∈ F) →
      (∀ μ ν x, μ ≠ ν → PlaqIn F μ ν x → hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / sp S.L S.k (i - 1)) ^ 2) →
      (∀ μ x, IsInteriorBond S F μ x → sp S.L S.k (i - 1) ^ 3 * ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖ ≤ t) →
      HasGaugeOn G (SequenceAverages.a0 S) U B.sites (sp S.L S.k i) (B.side * SequenceAverages.a0 S / sp S.L S.k i * (Cg * t)) := by
  obtain ⟨c₅, B₂, hc₅, hB₂, H⟩ := regular_box_gauge hG hL3 hOdd hSize hBox
  obtain ⟨rG, hr⟩ := G.exists_isLogRadius
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlog : 0 < Real.log (1 + rG) := Real.log_pos (by linarith only [hr.pos])
  refine ⟨min c₅ (Real.log (1 + rG) / (B₂ + 1)) / (20 * (L : ℝ) ^ 6), B₂ * (L : ℝ) ^ 6, by positivity, by positivity, ?_⟩
  intro S hSL hm hRM hk i hi B hB F U t ht hbud hU hF hplaq hcur
  subst hSL
  obtain ⟨hcube, hun, h10, h20⟩ := hB
  have ha := SequenceAverages.a0_pos S
  have hai := Lattices.sp_pos (k := S.k) S.Lpos i
  have hai' := Lattices.sp_pos (k := S.k) S.Lpos (i - 1)
  -- the units
  have h0i : SequenceAverages.a0 S ≤ sp S.L S.k i := by
    have h1 := sp_mono (S := S) (Nat.zero_le i)
    have h2 : sp S.L S.k 0 = SequenceAverages.a0 S := by show (S.L : ℝ) ^ 0 * _ = _; rw [pow_zero, one_mul]
    rwa [h2] at h1
  have hLi : ∀ l ≤ i, sp S.L S.k l ≤ S.L * sp S.L S.k (i - 1) := fun l hl => by
    refine (sp_mono (S := S) (show l ≤ (i - 1) + 1 by omega)).trans_eq ?_
    simp only [sp, pow_succ]
    ring
  have hσ : 0 < boxWidth S i := Nat.mul_pos (pow_pos S.Lpos _) (pow_pos S.Lpos _)
  have hσo : Odd (boxWidth S i) := (S.L_odd.pow).mul S.L_odd.pow
  have hlen : ∀ ν, B.len ν = B.side := fun ν => le_antisymm (B.len_le_side ν) (Finset.sup_le fun ρ _ => (hcube ρ ν).le)
  have hpos : ∀ ν, 0 < B.len ν / boxWidth S i := fun ν => Nat.div_pos (by rw [hlen ν]; omega) hσ
  have hsites := CoverBox.fineSites_toGridBox hσo hun hpos
  have hbs := CoverBox.boxSide_toGridBox S rfl hun hpos
  have hk1 : S.k - 1 + 1 ≤ S.k := by omega
  -- the points of the box, each within `a₀/2` of a site of the cube
  obtain ⟨X', hX'⟩ : ∃ X' : Set (Tor (ellT S.L S.mT)), X' = minimalOrbitCoverProjection S '' minimalOrbitCoverBox (SequenceAverages.a0 S) (B.toGridBox (boxWidth S i) hpos) (boxWidth S i) 0 := ⟨_, rfl⟩
  have hnear : ∀ p ∈ X', ∃ y ∈ B.sites, dist p (S.ef (ofs 0 y)) ≤ SequenceAverages.a0 S / 2 := by
    rintro _ hp
    rw [hX'] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨y, hy, hd⟩ := (B.toGridBox (boxWidth S i) hpos).exists_mem_fineSites_abs_sub_le ha hσo hz
    refine ⟨y, hsites ▸ hy, ?_⟩
    have e : S.ef (ofs 0 y) = minimalOrbitCoverProjection S (fun μ => SequenceAverages.a0 S * (y μ : ℝ)) := by
      rw [← minimalOrbit_coverProjection_reduce]
      exact congrArg S.ef (zero_add _)
    rw [e]
    refine (dist_pi_le_iff (by positivity)).2 fun ν => ?_
    rw [dist_eq_norm]
    show ‖((z ν : ℝ) : AddCircle (ellT S.L S.mT)) - ((SequenceAverages.a0 S * (y ν : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))‖ ≤ _
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm.trans (hd ν)
  have hFX : fineSet S (extSet S X' ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k i)) ⊆ F := fun w ⟨p, hp, hd⟩ => by
    obtain ⟨y, hy, hy'⟩ := hnear p hp
    exact hF w y hy ((dist_triangle _ p _).trans (add_le_add hd (hy'.trans (by linarith only [ha]))))
  have hcells : PairBox S X' i (B.toGridBox (boxWidth S i) hpos) := by
    refine ⟨fun ν => ?_, fun z hz => hX' ▸ mem_image_of_mem _ hz⟩
    show B.len ν / boxWidth S i ≤ 20 * S.L
    rw [hlen ν]
    refine (Nat.div_le_div_right h20).trans ?_
    rw [Nat.mul_div_cancel _ hσ]
    exact Nat.le_mul_of_pos_right _ S.Lpos
  -- the side in the unit `a_i`
  have hside : B.side * SequenceAverages.a0 S / sp S.L S.k i ≤ 20 * (S.L : ℝ) ^ S.mM := by
    rw [div_le_iff₀ hai]
    have h1 : (B.side : ℝ) ≤ 20 * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ i) := by exact_mod_cast h20
    refine (mul_le_mul_of_nonneg_right h1 ha.le).trans_eq ?_
    simp only [sp, SequenceAverages.a0]
    ring
  have hside0 : 0 ≤ B.side * SequenceAverages.a0 S / sp S.L S.k i := by positivity
  have hα : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
  have hS : B.side * SequenceAverages.a0 S / sp S.L S.k i * ((S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * t)) ≤ min c₅ (Real.log (1 + rG) / (B₂ + 1)) := by
    refine (mul_le_mul_of_nonneg_right hside (by positivity)).trans ?_
    rw [le_div_iff₀ (by positivity)] at hbud
    exact le_trans (le_of_eq (by ring)) hbud
  -- the bounds in the units of the sequence whose domains are the torus up to the order `i`
  have hfield : RetainedBaseFieldBounds (S := (univSeq S (S.k - 1) hk1).truncate i) hG
      (fineSet S (extSet S X' ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k i))) U ((S.L : ℝ) ^ 3 * t) := by
    intro l _
    have hl : ∀ x : Site (SequenceAverages.N0 ((univSeq S (S.k - 1) hk1).truncate i)), x ∈ ((univSeq S (S.k - 1) hk1).truncate i).toDomSeq.Ω l → l ≤ i := fun x hx => by
      by_contra h
      have h1 := Set.ext_iff.1 (truncate_Ω_of_lt (univSeq S (S.k - 1) hk1) (not_le.1 h)) (S.ef x)
      exact h1.1 hx
    have hsl := Lattices.sp_pos (k := S.k) S.Lpos l
    have hL1' : (1 : ℝ) ≤ S.L := hL1
    refine ⟨fun μ ν (x : Site (SequenceAverages.N0 S)) hP => ?_, fun μ (x : Site (SequenceAverages.N0 S)) hx _ h6 => ?_⟩
    · show hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤ (S.L : ℝ) ^ 3 * t * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2
      by_cases hμν : μ = ν
      · subst hμν
        rw [LatticePaths.plaq_self μ x, Units.val_one, sub_self, SupportCont.hs_zero]
        positivity
      refine (hplaq μ ν x hμν (plaqIn_mono S (inter_subset_left.trans hFX) hP)).trans ?_
      have h1 : SequenceAverages.a0 S / sp S.L S.k (i - 1) ≤ S.L * (SequenceAverages.a0 S / sp S.L S.k l) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hai' hsl]
        exact (mul_le_mul_of_nonneg_left (hLi l (hl x hP.1.2)) ha.le).trans_eq (by ring)
      have h2 : (SequenceAverages.a0 S / sp S.L S.k (i - 1)) ^ 2 ≤ (S.L : ℝ) ^ 3 * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) h1 2).trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1' (by norm_num)) (by positivity))
      exact (mul_le_mul_of_nonneg_left h2 ht).trans_eq (by ring)
    · have h1 := hcur μ x (WalkFamilies.six_interior hFX h6)
      show ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖ ≤ (S.L : ℝ) ^ 3 * t / sp S.L S.k l ^ 3
      rw [le_div_iff₀ (by positivity)]
      have h2 : sp S.L S.k l ^ 3 ≤ (S.L : ℝ) ^ 3 * sp S.L S.k (i - 1) ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hsl.le (hLi l (hl x hx.2)) 3
      calc ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖ * sp S.L S.k l ^ 3
          ≤ ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖ * ((S.L : ℝ) ^ 3 * sp S.L S.k (i - 1) ^ 3) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = (S.L : ℝ) ^ 3 * (sp S.L S.k (i - 1) ^ 3 * ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖) := by ring
        _ ≤ (S.L : ℝ) ^ 3 * t := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbox : BoxGauge (G := G) S U i (B.toGridBox (boxWidth S i) hpos)
      (B₂ * (boxSide S i (B.toGridBox (boxWidth S i) hpos) / sp S.L S.k i) * ((S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * t))) :=
    H ((univSeq S (S.k - 1) hk1).truncate i) rfl hm hRM (j := i) hi (X := X')
      (fun p _ => by
        rw [truncate_Ω_of_le _ le_rfl]
        exact (Set.ext_iff.1 (ite_eq_left (show i ≤ S.k - 1 + 1 by omega)) p).2 (mem_univ p))
      U hα (fun μ x _ _ => hU μ x) hfield _ hcells (by rw [show boxSide ((univSeq S (S.k - 1) hk1).truncate i) i _ = _ from hbs]; exact hS.trans (min_le_left _ _))
  rw [hbs] at hbox
  -- the form lies in the Lie algebra
  obtain ⟨K, hKe⟩ : ∃ K, K = B₂ * (B.side * SequenceAverages.a0 S / sp S.L S.k i) * ((S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * t)) := ⟨_, rfl⟩
  rw [← hKe] at hbox
  have hK0 : 0 ≤ K := by rw [hKe]; positivity
  have hKr : Real.exp (SequenceAverages.a0 S * (K / sp S.L S.k i)) - 1 ≤ rG := by
    have h1 : SequenceAverages.a0 S * (K / sp S.L S.k i) ≤ K := by
      rw [← mul_div_assoc, div_le_iff₀ hai, mul_comm]
      exact mul_le_mul_of_nonneg_left h0i hK0
    have h2 : K ≤ Real.log (1 + rG) := by
      have h3 := (le_div_iff₀ (by positivity)).1 (hS.trans (min_le_right _ _))
      have h4 : 0 ≤ B.side * SequenceAverages.a0 S / sp S.L S.k i * ((S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * t)) := by positivity
      rw [hKe]
      linarith only [h3, h4]
    have h5 := (Real.exp_le_exp.2 (h1.trans h2)).trans_eq (Real.exp_log (by linarith only [hr.pos]))
    linarith only [h5]
  obtain ⟨v, A, h1, h2, h3, h4, h5⟩ := WalkFamilies.StepGeometry.boxGaugeG_of_boxGauge hr hU hKr hbox
  rw [show (B.toGridBox (boxWidth S i) hpos).fineSites (boxWidth S i) 0 = B.sites from hsites] at h1 h2 h3 h4 h5
  have hred : ∀ z : Fin 4 → ℤ, reduceCover (SequenceAverages.N0 S) z = ofs 0 z := fun z => (zero_add _).symm
  have eK : K = B.side * SequenceAverages.a0 S / sp S.L S.k i * (B₂ * (S.L : ℝ) ^ 6 * t) := by rw [hKe]; ring
  classical
  refine ⟨fun z => if hz : z ∈ B.sites then ⟨v z, h1 z hz⟩ else 1, A, fun μ z hz hz' => ⟨h2 μ z hz hz', ?_, (h4 μ z hz hz').trans_eq eK⟩,
    fun μ ν z k0 k1 k2 k3 => (h5 μ ν z k0 k2 k1 k3).trans_eq eK⟩
  simp only [dite_eq_left hz, dite_eq_left hz']
  rw [mul_smul, ← hred]
  exact h3 μ z hz hz'

/-- **The condition (E2) of a regular gauge field** (`lem:layer-gauge-condition`): for a sequence `Ω` of domains, each of which contains the points within the distance `2Ma_i` of the
next one, and a gauge field which is regular on a set `Z` in the units of the layers of `Ω`. The set `Z` contains the points of `Ω_{i-1}` within the distance `21Ma_i` of `X` which are
within the distance `Ma_i` of `Ω_i`, for every `i ≤ j`. The cubes of the index `i` are treated with the bounds of the domain `Ω_{i-1}`. -/
theorem exists_layerGauges_of_regular (hG : G.LieInput) {L m₁ R₁ : ℕ} (hL3 : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ c₀ Cg : ℝ, 0 < c₀ ∧ 0 ≤ Cg ∧ ∀ (S : SeqDom), S.L = L → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM → 1 ≤ S.k →
      ∀ {j : ℕ}, j ≤ S.k → ∀ {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X Z : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {τ r : ℕ → ℝ} {Br : ℝ},
      (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S τ j Ω Z U → (∀ i ≤ j, 0 ≤ τ i) → Ω 0 = univ →
      (∀ i < j, ∀ x y, S.ef x ∈ Ω (i + 1) → dist (S.ef y) (S.ef x) ≤ 2 * ((S.L : ℝ) ^ S.mM * sp S.L S.k i) → S.ef y ∈ Ω i) →
      (∀ i ≤ j, ∀ w q y, S.ef q ∈ X → dist (S.ef w) (S.ef q) ≤ 21 * ((S.L : ℝ) ^ S.mM * sp S.L S.k i) → S.ef y ∈ Ω i →
        dist (S.ef w) (S.ef y) ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k i → S.ef w ∈ Ω (i - 1) → S.ef w ∈ Z) →
      (∀ i ≤ j, (S.L : ℝ) ^ S.mM * τ (i - 1) ≤ c₀) → (∀ i ≤ j, Cg * τ (i - 1) ≤ Br * r i) → LayerGauges S G Br Ω j X r U := by
  obtain ⟨c₀, Cg, hc₀, hCg, H⟩ := exists_gaugeOn_sizedCube (N := N) hG hL3 hOdd hSize hBox
  refine ⟨c₀, Cg, hc₀, hCg, ?_⟩
  intro S hSL hm hRM hk j hj Ω X Z U τ r Br hU hreg hτ h0 hsep hZ hbud hr
  have ha := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (zero_lt_one.trans_le hL1) _
  have key : ∀ i ≤ j, ∀ B : CoverBox, B.IsSizedCube (S.L ^ (S.mM + i)) → (∀ z ∈ B.sites, S.ef (ofs 0 z) ∈ Ω i) →
      HasGaugeOn G (SequenceAverages.a0 S) U {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X} (sp S.L S.k i) (B.side * SequenceAverages.a0 S / sp S.L S.k i * Br * r i) := by
    intro i hi B hB hBΩ
    by_cases he : ∃ q ∈ B.sites, S.ef (ofs 0 q) ∈ X
    swap
    · exact HasGaugeOn.of_empty (fun z (hz : z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X) => he ⟨z, hz.1, hz.2⟩) _ _ _
    obtain ⟨q, hq, hqX⟩ := he
    have hai := Lattices.sp_pos (k := S.k) S.Lpos i
    have h0i : SequenceAverages.a0 S ≤ sp S.L S.k i := by
      have h1 := sp_mono (S := S) (Nat.zero_le i)
      have h2 : sp S.L S.k 0 = SequenceAverages.a0 S := by show (S.L : ℝ) ^ 0 * _ = _; rw [pow_zero, one_mul]
      rwa [h2] at h1
    -- `M₁R₁a_i + a₀` is at most `Ma_i`, and for `i ≥ 1` at most `2Ma_{i-1}`
    have hRM' : (S.L : ℝ) * ((R₁ * S.L ^ m₁ : ℕ) : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hRM
    have hR2 : (2 : ℝ) ≤ ((R₁ * S.L ^ m₁ : ℕ) : ℝ) := by rw [hSL]; exact_mod_cast hSize
    have hL3' : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hR3 : ((R₁ * S.L ^ m₁ : ℕ) : ℝ) + 1 ≤ (S.L : ℝ) ^ S.mM := by
      have h1 := mul_le_mul_of_nonneg_right hL3' (zero_le_two.trans hR2)
      linarith only [h1, hR2, hRM']
    have hd1 : ((R₁ * S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k i + SequenceAverages.a0 S ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k i := by
      have h1 := mul_le_mul_of_nonneg_right hR3 hai.le
      linarith only [h1, h0i]
    obtain ⟨F, hF⟩ : ∃ F : Set (Site (SequenceAverages.N0 S)), F = {w | S.ef w ∈ Z ∧ S.ef w ∈ Ω (i - 1)} := ⟨_, rfl⟩
    have hFZ : F ⊆ RetainedSmallField.fineSet S Z := fun w hw => by rw [hF] at hw; exact hw.1
    have hFΩ : ∀ w ∈ F, S.ef w ∈ Ω (i - 1) := fun w hw => by rw [hF] at hw; exact hw.2
    have hg := H S hSL hm hRM hk (hi.trans hj) (B := B) (by rw [show boxWidth S i = S.L ^ (S.mM + i) from (pow_add _ _ _).symm]; exact hB)
      (F := F) (U := U) (hτ (i - 1) ((Nat.sub_le _ _).trans hi)) (hbud i hi) hU ?_
      (fun μ ν x hμν hP => hreg.plaq (i - 1) ((Nat.sub_le _ _).trans hi) μ ν x hμν (hFΩ _ hP.1) (plaqIn_mono S hFZ hP))
      (fun μ x hI => hreg.current (i - 1) ((Nat.sub_le _ _).trans hi) μ x (hFΩ _ hI.1.1) (WalkFamilies.isInteriorBond_mono hFZ hI))
    · refine (hg.mono (D' := {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X}) fun z hz => hz.1).mono_const ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hr i hi) (by positivity)
    · intro w y hy hd
      rw [hF]
      suffices h : dist (S.ef w) (S.ef (ofs 0 q)) ≤ 21 * ((S.L : ℝ) ^ S.mM * sp S.L S.k i) ∧ S.ef w ∈ Ω (i - 1) from
        ⟨hZ i hi w (ofs 0 q) (ofs 0 y) hqX h.1 (hBΩ y hy) (hd.trans hd1) h.2, h.2⟩
      constructor
      · -- two sites of the cube
        have hs : ∀ ν, |y ν - q ν| ≤ (20 * S.L ^ (S.mM + i) : ℕ) := fun ν => by
          have h1 := hy ν
          have h2 := hq ν
          have h3 : B.len ν ≤ 20 * S.L ^ (S.mM + i) := (B.len_le_side ν).trans hB.2.2.2
          rw [abs_le]
          omega
        have h1 := WalkFamilies.dist_projZ_le S y q hs
        have e : ∀ z : Fin 4 → ℤ, WalkFamilies.projZ S z = ofs 0 z := fun z => (zero_add _).symm
        rw [e, e] at h1
        have h2 : (((20 * S.L ^ (S.mM + i) : ℕ) : ℤ) : ℝ) * eta S.L S.k = 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k i) := by
          simp only [sp]
          push_cast
          ring
        rw [h2] at h1
        have h3 := dist_triangle (S.ef w) (S.ef (ofs 0 y)) (S.ef (ofs 0 q))
        linarith only [h1, h3, hd, hd1]
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact (Set.ext_iff.1 h0 _).2 (mem_univ _)
        · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          refine hsep l (Nat.lt_of_succ_le hi) (ofs 0 y) w (hBΩ y hy) (hd.trans ?_)
          have hal := Lattices.sp_pos (k := S.k) S.Lpos l
          have e : sp S.L S.k (l + 1) = S.L * sp S.L S.k l := by simp only [sp, pow_succ]; ring
          have h0l : SequenceAverages.a0 S ≤ sp S.L S.k l := by
            have h1 := sp_mono (S := S) (Nat.zero_le l)
            have h2 : sp S.L S.k 0 = SequenceAverages.a0 S := by show (S.L : ℝ) ^ 0 * _ = _; rw [pow_zero, one_mul]
            rwa [h2] at h1
          have h1 := mul_le_mul_of_nonneg_right hRM' hal.le
          have h2 : sp S.L S.k l ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k l := le_mul_of_one_le_left hal.le (one_le_pow₀ hL1)
          rw [e]
          linarith only [h1, h2, h0l]
  classical
  exact ⟨fun i hi B hB => key i hi.le B hB.1 fun z hz => (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hB.2.1 z hz)).1).2,
    fun B hB hBΩ => key j le_rfl B hB hBΩ⟩

end CoreLean.WilsonLoop

end
