module

public import CoreLean.WilsonLoop.Core.LumpedFamilyFar
public import CoreLean.WilsonLoop.Core.LumpedFamilyCell
public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.LumpedFamilyRelic

/-!
# Counting the uncollected terms in the old region

Core (`BALABAN_CORE.tex`), `def:collection`, `lem:lumped-oscillation`(6).
For the comparison at the third configuration the layer of the entire
set of the term matters. The contracted domain contains that set, so
even this layer is below the collection scale.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label CoreTerm

namespace LumpedOscillation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}
  {j : Fin n} {Y : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx}
  {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx}

/-- The upper layer of a surviving `𝐑`-term, including its width,
is strictly below its collection scale. -/
theorem layer_lt_collectScale (ht : t.IsDensityTerm c Dc Sp) (hY : Y ∈ t.action.rDomains t.label j) :
    t.label.layerIndex ((t.rFamily j).sites Y) (j + 1) < c.collection.collectScale C (j + 1) := by
  rw [TermAction.rDomains_eq ht.collection] at hY
  have hc := (mem_filter.1 hY).2.2
  have h2 := c.collection.le_collectScale (C := C) (j + 1)
  refine lt_of_not_ge fun h ↦ ?_
  have htop : c.collection.collectScale C (j + 1) ≤ t.label.topLayer ((t.rFamily j).sites Y) :=
    (le_max_iff.1 h).resolve_right (by omega)
  have hn := htop.trans (t.label.topLayer_le _)
  have hsub : (t.rFamily j).sites Y ⊆ t.label.collectSites c.collection hn Y :=
    (t.rFamily j).sites_subset_contractTo (c.collection.self_le_collectScale C (j + 1))
      (hn.trans t.label.ord_le) ((ht.rTerm j).fitsCollection (by omega)) Y
  refine hc ⟨hn,fun hd ↦ ?_⟩
  have hsmall : t.label.topLayer ((t.rFamily j).sites Y) ≤
      c.collection.collectScale C (j + 1) - 1 := by
    refine Finset.sup_le fun i hi ↦ ?_
    change i ≤ _
    by_contra! hlt
    obtain ⟨x,hx,hΩ⟩ := not_disjoint_iff.1 (mem_filter.1 hi).2
    exact disjoint_left.1 hd (hsub hx)
      (antitone_nat_of_succ_le t.label.Ω_succ_subset (by omega) hΩ)
  omega

/-- Short attached `𝐑`-terms have their full sets in the comparison
region and their counting layers at most `h`. -/
theorem short_rTerm_inside (ht : t.IsDensityTerm c Dc Sp) (hX : t.label.IsSmallOld P X)
    (hR : 16 ≤ C.R (P.oldOrder n)) (hj : j.val + 1 ≤ P.oldOrder n)
    (hY : Y ∈ t.action.rDomains t.label j)
    (ha : ¬ Disjoint ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites Y)
      (t.label.Z (P.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X))
    (hd : (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y ≤
      (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (j + 1)) / 2) :
    (t.rFamily j).sites Y ⊆ t.label.thirdInsideSites P X 8 ∧
      t.label.layerIndex ((t.rFamily j).sites Y) (j + 1) ≤ P.oldOrder n := by
  have hw : (t.rFamily j).width ≤ 3 := by
    rcases (ht.rTerm j).width_eq with h|h <;> rw [h]; decide
  have h := inside_of_small_attached hX hj hR
    (Cubes.mem_domains.1 (TermAction.mem_rDomains.1 hY).1) ha hd hw
  exact ⟨h,layer_le_of_inside hX h hj⟩

/-- The sum of the class bounds for one layer in (6). Each scale
pays for the extra blocks between its own scale and the counting
layer through `lem:collection-depth`. -/
theorem sum_rTerm_layer (ht : t.IsDensityTerm c Dc Sp) (hX : t.label.IsSmallOld P X)
    {s : StepNumbers} {D : ThresholdData} {κ₀ f a : ℝ} (hs : s.IsAdmissible D C)
    (hγ : D.γ ≤ Real.exp (-(1 / 2))) (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁)
    (hf : 0 < f) (ha : 0 < a) (hκ₀ : 6 < κ₀) (hκ : kappaC ≤ c.κ)
    (hρ : ∀ i ≤ n, c.collection.ρ₀ i = s.α₀ i / f ∧ c.collection.ρ₁ i = s.α₁ i / f ∧
      c.collection.ρ₂ i = a * c.collection.ρ₀ i)
    (hϱ : ∀ i ≤ n, c.ϱ i = s.ĝ i ^ κ₀)
    {l : ℕ} (hl : l ≤ P.oldOrder n)
    (I : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx))
    (hI : ∀ j, ∀ Y ∈ I j, Y ∈ t.action.rDomains t.label j ∧
      t.label.layerIndex ((t.rFamily j).sites Y) (j + 1) = l ∧
      (t.rFamily j).sites Y ⊆ t.label.thirdInsideSites P X 8) :
    ∑ j, ∑ Y ∈ I j, 2 * c.ϱ (j + 1) *
      Real.exp (-c.κ * (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y) ≤
      (100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 * (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) *
        (c.collection.depthConstant D C f a) ^ 4 * (2 * PolymerGrid.D7) *
        scaleSum D.cg (κ₀ - 4) := by
  have h₇ := PolymerGrid.D7_pos
  have hsum := hs.sum_rpow_le (hγ.trans (Real.exp_le_one_iff.2 (by norm_num)))
    (p := κ₀ - 4) (by linarith only [hκ₀]) t.label.ord_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun j : Fin n ↦ j.val + 1)
    (fun j _ k _ he ↦ Fin.ext (Nat.add_right_cancel he)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.1 hj
    exact mem_Icc.2 ⟨Nat.succ_pos _,k.isLt⟩
  · intro j _
    have hg := hs.ĝ_pos _ (t.label.succ_le_k j)
    by_cases hne : (I j).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne,sum_empty]
      positivity
    obtain ⟨Y,hY⟩ := hne
    obtain ⟨hy,he,_⟩ := hI j Y hY
    have hjl : j.val + 1 ≤ l := he ▸ le_max_right _ _
    have hd := layer_lt_collectScale ht hy
    rw [he,CollectionRadii.collectScale] at hd
    have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
    obtain ⟨h₀,h₁,h₂⟩ := hρ _ j.isLt
    have hpow := (pow_le_pow_right₀ hL (show l - (j.val + 1) ≤ c.collection.depth C (j + 1)
      by omega)).trans (CollectionRadii.pow_depth_le hs hγ hq₀ hq₁ hf ha
        (t.label.succ_le_k j) h₀ h₁ h₂)
    let W := t.label.oldNbhd X (P.oldOrder n) 3
    let g := C.pi (j + 1) (t.label.succ_le_k j)
    let B := 2 * s.ĝ (j + 1) ^ κ₀
    let v := fun Y ↦ B * Real.exp (-c.κ * g.linSize Y)
    have hdom : ∀ Y ∈ I j, Y ∈ Cubes.domains g.num ∧ g.unionSites Y ⊆ W := by
      intro Y hY
      obtain ⟨hr,_,hs'⟩ := hI j Y hY
      exact ⟨(TermAction.mem_rDomains.1 hr).1, fun _ hx ↦
        (mem_filter.1 (hs' (unionSites_mono (subset_enlargeIter _ Y) hx))).1⟩
    have hB : 0 ≤ B := by unfold B; positivity
    have hnorm := norm_sum_domains_in_le hκ hB hdom (fun Y ↦ (v Y : ℂ)) (fun Y _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold v; positivity)])
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hnorm
    have hcard : (#(g.inner W) : ℝ) ≤ (100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
        (C.L : ℝ) ^ (4 * (P.oldOrder n - (j.val + 1))) := by
      exact_mod_cast card_old_blocks_le hX (hjl.trans hl)
    simp only [hϱ _ j.2]
    refine ((le_abs_self _).trans hnorm).trans
      ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    rw [show 4 * (P.oldOrder n - (j.val + 1)) =
        4 * (P.oldOrder n - l) + (l - (j.val + 1)) * 4 by omega,
      pow_add,pow_mul (C.L : ℝ) (l - (j.val + 1))]
    calc
      _ ≤ (100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
          ((C.L : ℝ) ^ (4 * (P.oldOrder n - l)) *
            (c.collection.depthConstant D C f a / s.ĝ (j + 1)) ^ 4) * (B * PolymerGrid.D7) := by
        gcongr
      _ = _ := by
        rw [Real.rpow_sub hg,Real.rpow_ofNat]
        unfold B
        ring
  · intro i hi _
    have := hs.ĝ_pos i ((mem_Icc.1 hi).2.trans t.label.ord_le)
    positivity

/-- The domain and scale of an uncollected reading in the body. -/
abbrev BodyRIndex (t : CoreTerm C G n) :=
  Σ i : Fin n, Finset (C.pi (i + 1) (t.label.succ_le_k i)).Idx

/-- The attached domains of the uncollected terms below the far cutoff. -/
def shortRDomains (t : CoreTerm C G n) (P : OperationParams)
    (X : Finset (C.pi n t.label.ord_le).Idx) (j : Fin n) :
    Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx) :=
  (t.action.rDomains t.label j).filter fun Y ↦ Y ∈ t.label.domainsIn (t.label.bodyDomain X 0) j ∧
    j.val + 1 ≤ P.oldOrder n ∧
    ¬ Disjoint ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites Y)
      (t.label.Z (P.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X) ∧
    (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y ≤
      (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (j + 1)) / 2

/-- The counting layer of an uncollected reading. -/
def bodyRLayer (t : CoreTerm C G n) (i : BodyRIndex t) : ℕ :=
  t.label.layerIndex ((t.rFamily i.1).sites i.2) (i.1 + 1)

/-- The total change of the short uncollected terms in the body.
The constant `K` is the depth constant of `lem:collection-depth`,
fixed once the box size and collection radii have been chosen. -/
theorem forSmall_body_rTerms (D : ThresholdData) {L : ℕ} (hL : 16 ≤ L)
    (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {κ₀ f a ε : ℝ}
    (hκ₀ : 6 < κ₀) (hf : 0 < f) (ha : 0 < a) (K : ℝ) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
      {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
      {X : Finset (C.pi n t.label.ord_le).Idx}, t.IsDensityTerm c Dc Sp → t.label.IsSmallOld P X →
      kappaC ≤ c.κ → c.collection.depthConstant D C f a = K →
      (∀ i ≤ n, c.collection.ρ₀ i = s.α₀ i / f ∧ c.collection.ρ₁ i = s.α₁ i / f ∧
        c.collection.ρ₂ i = a * c.collection.ρ₀ i) → (∀ i ≤ n, c.ϱ i = s.ĝ i ^ κ₀) →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      let S := univ.sigma (shortRDomains t P X)
      let Z := fun i ↦ logInv (s.ĝ n) ^ (7 * D.r) * (C.L : ℝ) ^ (8 * (P.oldOrder n - bodyRLayer t i))
      ∀ (F : ScaleForms N C.size) (p : t.Pending)
        (U : BodyRIndex t → ℂ → Config N C.size) (b : BodyRIndex t → ℂ → TermPieceReading N C),
      let V := fun i z ↦ (b i z).pieceRep (U i z)
      (∀ i ∈ S, (∀ μ x, AnalyticOnNhd ℂ
        (fun z ↦ (V i z μ x : Matrix (Fin N) (Fin N) ℂ)) (Metric.ball 0 (Z i))) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) (Z i), (∀ μ x, V i z μ x ∈ G.complexified) ∧
          PairOn.ofCurrent (C.spacing 0) c.hG _ (V i z) ∈ (t.rFamily i.1).domain i.2) →
      let v := fun i z ↦ t.bodyTermValue Dc c (U i z) (b i z) F p
        (.inr (.inr (.inr (.inr (.inl i)))))
      ‖(∑ i ∈ S, v i 1) - ∑ i ∈ S, v i 0‖ ≤ ε := by
  have h₇ := PolymerGrid.D7_pos
  have hcg := D.cg_pos
  have hs₀ : 0 ≤ scaleSum D.cg (κ₀ - 4) := tsum_nonneg fun _ ↦ by positivity
  let A := 100 ^ 4 * K ^ 4 * (2 * PolymerGrid.D7) * scaleSum D.cg (κ₀ - 4)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨γ₁,h₁,h₁',H⟩ := forSmall_old_layers D (show 1 < L by omega) hA hε
  refine ⟨min γ₁ (Real.exp (-1)),lt_min h₁ (Real.exp_pos _),(min_le_left _ _).trans_lt h₁',?_⟩
  intro γ hγ hsmall s C hs hCL N _ G _ n t c Dc Sp P X ht hX hκ he hρ hϱ N₀ hd S Z F p U b V hv v
  have hg := hsmall.trans (min_le_right _ _)
  have hlog : 1 < logInv γ := by
    refine lt_of_lt_of_le ?_ (logInv_anti hγ hg)
    rw [logInv_eq,Real.log_exp]
    norm_num
  have hR : 16 ≤ C.R (P.oldOrder n) := (show 16 ≤ C.L by omega).trans
    (hs.L_le_R hlog (hX.oldOrder_lt.le.trans t.label.ord_le))
  have hgeo (i : BodyRIndex t) (hi : i ∈ S) :
      i.2 ∈ t.action.rDomains t.label i.1 ∧
      (t.rFamily i.1).sites i.2 ⊆ t.label.thirdInsideSites P X 8 ∧ bodyRLayer t i ≤ P.oldOrder n := by
    obtain ⟨hY,_,hj,hz,hsize⟩ := mem_filter.1 (mem_sigma.1 hi).2
    exact ⟨hY,short_rTerm_inside ht hX hR hj hY hz hsize⟩
  let M := fun i : BodyRIndex t ↦ 2 * c.ϱ (i.1 + 1) *
    Real.exp (-c.κ * (C.pi (i.1 + 1) (t.label.succ_le_k i.1)).linSize i.2)
  have hval (i : BodyRIndex t) (z : ℂ) : v i z =
      t.rFamily i.1 i.2 (PairOn.ofCurrent (C.spacing 0) c.hG _ (V i z)) -
      t.rFamily i.1 i.2 (PairOn.ofCurrent (C.spacing 0) c.hG _ 1) := by cases i; rfl
  have hsum := H γ hγ (hsmall.trans (min_le_left _ _)) hs hCL n t.label.ord_le N₀ P.depth hd
    S (bodyRLayer t) v M
  rw [← hCL] at hsum
  refine hsum (fun i hi ↦ (hgeo i hi).2.2) ?_ ?_ ?_
  · intro l hl
    have hc := sum_rTerm_layer ht hX hs (hg.trans (Real.exp_le_exp.2 (by norm_num)))
      hq₀ hq₁ hf ha hκ₀ hκ hρ hϱ hl
      (fun j ↦ (shortRDomains t P X j).filter fun Y ↦ bodyRLayer t ⟨j,Y⟩ = l)
      (fun j Y hY ↦ by
        obtain ⟨hm,hl'⟩ := mem_filter.1 hY
        obtain ⟨hr,hs',_⟩ := hgeo ⟨j,Y⟩ (mem_sigma.2 ⟨mem_univ _,hm⟩)
        exact ⟨hr,hl',hs'⟩)
    unfold S
    rw [filter_sigma,sum_sigma]
    refine hc.trans ?_
    have hL₁ : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
    have hprod : (1 : ℝ) ≤ C.L * (C.R (n - P.depth + 1) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hL₁ (Nat.one_le_cast.2 (pow_pos C.L_pos _))
    calc
      _ = A * (C.L * C.R (n - P.depth + 1) : ℝ) ^ 4 *
          (C.L : ℝ) ^ (4 * (n - P.depth - l)) := by
        unfold A
        rw [← he]
        change (100 * (C.L * C.R (n - P.depth + 1)) : ℝ) ^ 4 * (C.L : ℝ) ^ (4 * (n - P.depth - l)) *
          (c.collection.depthConstant D C f a) ^ 4 * _ * scaleSum D.cg (κ₀ - 4) = _
        ring
      _ ≤ _ := by gcongr <;> omega
  · intro i hi z hz
    rw [funext (hval i)]
    obtain ⟨hu,hm⟩ := hv i hi
    have hr := (ht.rTerm i.1).holomorphicAlong i.2
      (TermAction.mem_rDomains.1 (hgeo i hi).1).1
    have hball := Metric.isOpen_ball.eventually_mem hz
    exact (HolomorphicAlongFamilies.analyticAt_comp hr
      (ψ := fun z ↦ PairOn.ofCurrent (C.spacing 0) c.hG _ (V i z))
      (hball.mono fun w hw ↦ (PairOn.analyticAt_toAmbient_ofCurrent _ _ _
        (U := V i) (fun μ x ↦ hu μ x w hw)).differentiableAt)
      (hball.mono fun w hw ↦ ⟨(hm w hw).2,PairOn.memComplexified_ofCurrent _ _ (hm w hw).1⟩)).sub
      analyticAt_const
  · intro i hi z hz
    have hx : 0 < logInv (s.ĝ n) := one_pos.trans (hlog.trans_le (hs.logInv_ge t.label.ord_le))
    have hL' := C.L_pos
    have h0 : (0 : ℂ) ∈ Metric.ball 0 (Z i) := Metric.mem_ball_self (by unfold Z; positivity)
    have hr := (ht.rTerm i.1).norm_le i.2 (TermAction.mem_rDomains.1 (hgeo i hi).1).1
    rw [hval,hval]
    unfold M
    rw [sub_sub_sub_cancel_right,mul_assoc,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hr _ ((hv i hi).2 z hz).2) (hr _ ((hv i hi).2 0 h0).2))

/-- The remaining attached domains of the uncollected terms. -/
def farRDomains (t : CoreTerm C G n) (P : OperationParams)
    (X : Finset (C.pi n t.label.ord_le).Idx) (j : Fin n) :
    Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx) :=
  (t.action.rDomains t.label j).filter fun Y ↦ Y ∈ t.label.domainsIn (t.label.bodyDomain X 0) j ∧
    j.val + 1 ≤ P.oldOrder n ∧
    ¬ Disjoint ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites Y)
      (t.label.Z (P.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X) ∧
    (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (j + 1)) / 2 <
      (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y

/-- The large uncollected domains in (6) require only the readings at
the two ends of the move. -/
theorem forSmall_far_rTerms (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {κ₀ ε : ℝ} (hκ₀ : 0 ≤ κ₀) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
      {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
      {X : Finset (C.pi n t.label.ord_le).Idx}, t.IsDensityTerm c Dc Sp → t.label.IsSmallOld P X →
      kappaC + 1 ≤ c.κ → (∀ i ≤ n, c.ϱ i = s.ĝ i ^ κ₀) →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      ∀ (F : ScaleForms N C.size) (p : t.Pending) (U V : Config N C.size)
        (b b₀ : TermPieceReading N C),
      (∀ j, ∀ Y ∈ farRDomains t P X j,
        PairOn.ofCurrent (C.spacing 0) c.hG _ (b.pieceRep U) ∈ (t.rFamily j).domain Y ∧
        PairOn.ofCurrent (C.spacing 0) c.hG _ (b₀.pieceRep V) ∈ (t.rFamily j).domain Y) →
      let τ := fun i : BodyRIndex t ↦ (Sum.inr (.inr (.inr (.inr (.inl i)))) : t.label.TermIdx)
      ‖∑ j, ∑ Y ∈ farRDomains t P X j,
        (t.bodyTermValue Dc c U b F p (τ ⟨j,Y⟩) - t.bodyTermValue Dc c V b₀ F p (τ ⟨j,Y⟩))‖ ≤ ε := by
  obtain ⟨γ₁,h₁,hsmall₁,H⟩ := forSmall_far_body D hL two_pos.le hε
  refine ⟨γ₁,h₁,hsmall₁,?_⟩
  intro γ hγ hsmall s C hs hCL N _ G _ n t c Dc Sp P X ht hX hκ hϱ N₀ hd F p U V b b₀ hm τ
  refine H γ hγ hsmall hs hCL hX N₀ hd _ hκ (farRDomains t P X) _ ?_
  intro j Y hY
  obtain ⟨hmem,h₀'⟩ := hm j Y hY
  obtain ⟨hr,hd,hj,_,hsize⟩ := mem_filter.1 hY
  have hdom := (TermAction.mem_rDomains.1 hr).1
  refine ⟨hdom, unionSites_subset_of_mem_domainsIn hd, ?_, ?_⟩
  · rw [bodyFarSize,ite_eq_left hj,div_mul_eq_mul_div]
    exact hsize.le
  · have hn := (ht.rTerm j).norm_le Y hdom
    have hle : c.ϱ (j + 1) ≤ 1 := by
      rw [hϱ _ j.2]
      exact Real.rpow_le_one (hs.ĝ_pos _ (t.label.succ_le_k j)).le
        ((hs.ĝ_le _ (t.label.succ_le_k j)).trans (hsmall.trans hsmall₁.le)) hκ₀
    let R := t.rFamily j
    change ‖(R Y (PairOn.ofCurrent (C.spacing 0) c.hG _ (b.pieceRep U)) -
      R Y (PairOn.ofCurrent (C.spacing 0) c.hG _ 1)) -
      (R Y (PairOn.ofCurrent (C.spacing 0) c.hG _ (b₀.pieceRep V)) -
      R Y (PairOn.ofCurrent (C.spacing 0) c.hG _ 1))‖ ≤ _
    rw [sub_sub_sub_cancel_right,two_mul]
    exact (norm_sub_le ..).trans ((add_le_add (hn _ hmem) (hn _ h₀')).trans
      (add_le_add (mul_le_of_le_one_left (Real.exp_nonneg _) hle)
        (mul_le_of_le_one_left (Real.exp_nonneg _) hle)))

end LumpedOscillation

end CoreLean.WilsonLoop

end
