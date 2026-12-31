module

public import CoreLean.RegMem7
public import CoreLean.WilsonLoop.Core.DeepPairs
public import CoreLean.WilsonLoop.Core.JoinedFamily

@[expose] public section

/-!
# A joined pair of the next scale is a member of a family of pairs of the step

Core (`BALABAN_CORE.tex`), `lem:sets-in-spaces`, `lem:gauge-margin`, `prop:chain-membership`(ii), (iv). A pair of `𝔈_{n+1}(X; ρ)` on an interior domain, which is
joined to real pairs, is a member of a family as in `PairFam.IsFormed`: the pairs of the family have representatives in the space of the scale `n + 1`, because their
gauge field is regular on a margin about the domain, and the moved pairs over them are joined pairs of the lower scales, where the old terms are defined.

* `JoinedToReal.segment`: the members of the family on the segment from `−i` to `i` are joined pairs.
* `ExplicitConditions.divergenceForms`: the forms of the explicit conditions on an interior domain, in the one unit of the domain.
* `RTermFamily.IsDefinedOnJoined`: the terms of a family are defined, with their transports, at the joined pairs.
* `HasMargin`, `HasRegularRoots`: the regularity of the gauge fields of the roots on a margin; `Formed.hasMargin`: that of the formed pairs.
* `PairFam.exists_of_joined`: the family.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The members of the family of a joined pair** on the segment from `−i` to `i` are joined pairs, with the same label and the same gauge field. -/
theorem JoinedToReal.segment {𝔓 : Set (PairData S N × BaseForms N S)} {p : PairData S N × BaseForms N S} {Pz : ℂ → PairData S N} {Fz : ℂ → BaseForms N S}
    (h1 : ∀ z, (Pz z).j = p.1.j ∧ (Pz z).Ω = p.1.Ω ∧ (Pz z).X = p.1.X ∧ (Pz z).U = p.1.U)
    (h2 : ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z => ((Pz z).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ μ x, AnalyticAt ℂ (fun z => (Pz z).J μ x) (y * Complex.I)) ∧ FormsAnalyticAt p.1.X Fz (y * Complex.I))
    (h3 : ∀ᶠ r : ℝ in 𝓝 0, (Pz r).IsReal G ∧ FormsReal G p.1.X (Fz r)) (h4 : ∀ y ∈ Icc (-1 : ℝ) 1, (Pz (y * Complex.I), Fz (y * Complex.I)) ∈ 𝔓)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : JoinedToReal G 𝔓 (Pz (t * Complex.I), Fz (t * Complex.I)) := by
  have hm : ∀ y ∈ Icc (-1 : ℝ) 1, t * y ∈ Icc (-1 : ℝ) 1 := fun y hy => abs_le.1 (by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 ht) (abs_nonneg _) (abs_le.2 hy))
  have e : ∀ y : ℝ, ((t : ℂ)) * (y * Complex.I) = ((t * y : ℝ) : ℂ) * Complex.I := fun y => by push_cast; ring
  have hl : ∀ z : ℂ, AnalyticAt ℂ (fun z => (t : ℂ) * z) z := fun z => analyticAt_const.mul analyticAt_id
  have ha : ∀ {f : ℂ → Matrix (Fin N) (Fin N) ℂ} {y : ℝ}, AnalyticAt ℂ f (((t * y : ℝ) : ℂ) * Complex.I) →
      AnalyticAt ℂ (fun z => f ((t : ℂ) * z)) (y * Complex.I) := fun {f y} hf =>
    AnalyticAt.comp (g := f) (f := fun z => (t : ℂ) * z) (x := (y : ℂ) * Complex.I) (by rw [e]; exact hf) (hl _)
  have hX := (h1 (t * Complex.I)).2.2.1
  refine ⟨fun z => Pz ((t : ℂ) * z), fun z => Fz ((t : ℂ) * z), rfl, rfl, fun z => ?_, fun y hy => ?_, ?_, fun y hy => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h1 ((t : ℂ) * z)
    obtain ⟨b1, b2, b3, b4⟩ := h1 (t * Complex.I)
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm⟩
  · obtain ⟨a1, a2, a3⟩ := h2 _ (hm y hy)
    refine ⟨fun μ x => ha (a1 μ x), fun μ x => ha (a2 μ x), ?_⟩
    show FormsAnalyticAt (Pz (t * Complex.I)).X (fun z => Fz ((t : ℂ) * z)) (y * Complex.I)
    rw [hX]
    exact ⟨fun μ x hx => ha (a3.A μ x hx), fun μ ν x hne hx => ha (a3.K μ ν x hne hx), fun x hx => ha (a3.ψ x hx), fun μ x hx => ha (a3.p μ x hx), fun μ x hx => ha (a3.base μ x hx)⟩
  · have hc : Filter.Tendsto (fun r : ℝ => t * r) (𝓝 0) (𝓝 0) := by
      have h5 : Continuous fun r : ℝ => t * r := continuous_const.mul continuous_id
      exact (h5.tendsto 0).trans_eq (congrArg 𝓝 (mul_zero t))
    filter_upwards [hc.eventually h3] with r hr
    show (Pz ((t : ℂ) * (r : ℂ))).IsReal G ∧ FormsReal G (Pz (t * Complex.I)).X (Fz ((t : ℂ) * (r : ℂ)))
    rw [hX, ← Complex.ofReal_mul]
    exact hr
  · show (Pz ((t : ℂ) * (y * Complex.I)), Fz ((t : ℂ) * (y * Complex.I))) ∈ 𝔓
    rw [e]
    exact h4 _ (hm y hy)

/-- **The forms of the explicit conditions on an interior domain** are forms of the second entry with the numbers in the one unit of the domain. The gauge field and
the second entry may be changed where the conditions do not read them. -/
theorem ExplicitConditions.divergenceForms {βd : ℝ} {P : PairData S N} (hN : 4 * (S.L ^ P.j + 2) < SequenceAverages.N0 S) (hint : P.IsInterior) {d ρ₀ ρ₁ : ℕ → ℝ}
    {CJ : ℝ} {F : BaseForms N S} (hq : ExplicitConditions S G βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U F.A F.K F.ψ F.p) {γ : ℝ} (hγ : 0 ≤ γ)
    (hd : d P.j * (ρ₀ P.j / CJ) ≤ γ) {U' : Config N (SequenceAverages.N0 S)} (hU : ∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S P.X) μ, P.U μ x = U' μ x)
    {J' : Form1 N (SequenceAverages.N0 S)} (hJ : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S P.X) μ x → J' μ x = P.J μ x) :
    DivergenceFormsOn S hG βd P.X U' P.j γ J' F.K F.ψ F.p := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos P.j
  have h2 : 0 ≤ γ / sp S.L S.k P.j ^ 2 := by positivity
  have h3 : 0 ≤ γ / sp S.L S.k P.j ^ 3 := by positivity
  have hhol : ∀ {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O) {x x' : Site (SequenceAverages.N0 S)} {Γ : List (Bond (SequenceAverages.N0 S))},
      pairBox S O hO x x' ⊆ P.X → Blocks.d1 x x' ≤ S.L ^ P.j → Transports.IsShortest x x' Γ → U'.hol Γ = P.U.hol Γ := fun {O} hO h0 {x x' Γ} hb hd' hs' => by
    have hN' : 4 * Blocks.d1 x x' < SequenceAverages.N0 S := by
      have := Nat.mul_le_mul_left 4 hd'; omega
    have hpath := shortest_pairBox S hO h0 hs' hN'
    exact RetainedUnit.hol_congr U' P.U Γ fun b hb' => (val_congr_of_ends hU ⟨hb (hpath b hb').1, hb (hpath b hb').2⟩).symm
  refine ⟨hq.K_mem, hq.ψ_mem, hq.p_mem, fun μ x hx => ?_, ?_, ?_, ?_, ?_, ?_, hq.K_skew⟩
  · rw [hJ μ x hx, hq.second μ x hx]
    have e1 : Ds2 (aC S) P.U F.K μ x = Ds2 (aC S) U' F.K μ x := Ds2_congr_stencil (fun ν hν => hU ν _ ⟨(hx.2 ν hν).2.1, by
      rw [sub_add_cancel]; exact hx.1.1⟩) fun _ _ => ⟨rfl, rfl⟩
    have e2 : D0 (aC S) P.U F.ψ μ x = D0 (aC S) U' F.ψ μ x := by
      unfold D0 Dfw
      rw [hU μ x hx.1]
    rw [e1, e2]
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((supOn_le_iff h2).2 fun q hq' => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    exact (hq.K_sup _ q.2.2 (hint.inLayer hq'.2.1) q.1 q.2.1 hq'.1 hq'.2).trans hd
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((holderNormOn_le_iff h2).2 fun q x x' Γ hb hx hd' hs' => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    have hx0 : x ∈ RetainedSmallField.fineSet S P.X := by
      have h4 := hb.2 (corner_mem_pairBox_left S (squareOffsets_nonempty q.1 q.2) (o := 0) (by simp [squareOffsets]) (fun κ => by simp) (by omega) x x')
      rwa [offSite_zero] at h4
    rw [hhol _ (by simp [squareOffsets]) hb.2 hd' hs']
    exact (hq.K_holder _ x (hint.inLayer hx0) q.1 q.2 x' Γ hb.1 hb.2 hx hd' hs').trans hd
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((supOn_le_iff h2).2 fun x hx => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    exact (hq.ψ_sup _ x (hint.inLayer hx) hx).trans hd
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((holderNormOn_le_iff h2).2 fun q x x' Γ hb hx hd' hs' => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    rw [hhol _ (by simp [siteOffsets]) hb hd' hs']
    exact (hq.ψ_holder _ x (hint.inLayer (sites_of_box hb (by omega)).1) x' Γ hb hx hd' hs').trans hd
  · refine (le_div_iff₀' (pow_pos hs 3)).1 ((supOn_le_iff h3).2 fun q hq' => (le_div_iff₀' (pow_pos hs 3)).2 ?_)
    exact (hq.p_sup _ q.2 (hint.inLayer hq'.1.1) q.1 hq').trans hd

/-- The second entry of a pair with the explicit conditions has values in `𝔤^c` at the interior bonds. -/
theorem ExplicitConditions.second_mem (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) {βd : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {Ub U : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {F : BaseForms N S}
    (hq : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U F.A F.K F.ψ F.p) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : IsInteriorBond S (RetainedSmallField.fineSet S X) μ x) : J μ x ∈ G.lieC := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hU : ∀ μ x, U μ x ∈ G.complexified := fun μ x => hc (hq.real_mem μ x)
  have e1 : Ds2 (aC S) U F.K μ x = Ds2 (aC S) U (restrK S X F.K) μ x := Ds2_congr_stencil (fun _ _ => rfl) fun ν hν =>
    ⟨restrK_agree F.K ν μ x hν (RetainedSmallField.plaqIn_swap (hx.2 ν hν).1), restrK_agree F.K ν μ _ hν (RetainedSmallField.plaqIn_swap (hx.2 ν hν).2)⟩
  have e2 : D0 (aC S) U F.ψ μ x = D0 (aC S) U (restrψ S X F.ψ) μ x := by
    unfold D0 Dfw
    rw [restrψ_agree F.ψ _ hx.1.1, restrψ_agree F.ψ _ hx.1.2]
  rw [hq.second μ x hx, e1, e2]
  refine (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (WalkFamilies.Ds2_mem_lieC hG _ hU (fun μ ν y => ?_) μ x) (D0_mem_lieC hG _ hU (fun y => ?_) μ x))
    (hq.p_mem μ x hx)
  · unfold restrK
    split_ifs with h
    · exact hq.K_mem μ ν y h.1 h.2
    · exact h0
  · unfold restrψ
    split_ifs with h
    · exact hq.ψ_mem y h
    · exact h0

/-- The forms of a pair with the restrictions of given forms are these forms where the conditions on the set read them. -/
theorem pairForms_restrict (S : SeqDom) (Y : Set (Tor (ellT S.L S.mT))) (F : BaseForms N S) :
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S Y) μ, (pairForms S Y (restrictForm S Y F.A) (restrK S Y F.K) (restrψ S Y F.ψ) F.p).A μ x = F.A μ x) ∧
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Y) μ ν x →
        (pairForms S Y (restrictForm S Y F.A) (restrK S Y F.K) (restrψ S Y F.ψ) F.p).K μ ν x = F.K μ ν x) ∧
      (∀ x ∈ RetainedSmallField.fineSet S Y, (pairForms S Y (restrictForm S Y F.A) (restrK S Y F.K) (restrψ S Y F.ψ) F.p).ψ x = F.ψ x) ∧
      ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x →
        (pairForms S Y (restrictForm S Y F.A) (restrK S Y F.K) (restrψ S Y F.ψ) F.p).p μ x = F.p μ x :=
  ⟨fun _ _ hx => formValue_on S (restrictForm S Y F.A) hx, fun μ ν x hne hx => (ite_eq_left ⟨hne, hx⟩).trans (restrK_agree F.K μ ν x hne hx).symm,
    fun x hx => (ite_eq_left hx).trans (restrψ_agree F.ψ x hx).symm, fun _ _ hx => ite_eq_left hx⟩

/-- **The fields of a move with the function `ψ' = 0`.** -/
theorem IsMoveField.of_form {Q : PairSetting hG S} {n : ℕ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {h : ℝ} (h0 : 0 ≤ h)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC) (hF : FieldBounds S X n U Q.βd h A) : IsMoveField Q n X U h A 0 :=
  ⟨hA, fun x => (G.lieCSubmodule hG).zero_mem, hF,
    by rw [show sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) = 0 from
        le_antisymm ((supOn_le_iff le_rfl).2 fun x _ => (norm_zero (E := Matrix (Fin N) (Fin N) ℂ)).le) (supOn_nonneg fun _ => norm_nonneg _), mul_zero]
       exact h0,
    by rw [show holder0On S X n U Q.βd (0 : Form0 N (SequenceAverages.N0 S)) = 0 from
        le_antisymm ((holderNormOn_le_iff (f := fun _ : Unit => (0 : Form0 N (SequenceAverages.N0 S))) le_rfl).2 fun _ x x' γ _ _ _ _ => by
          simp [Ad]) holderNormOn_nonneg, mul_zero]
       exact h0⟩

/-- **The gauges of the lower scales on an interior domain** (`lem:deep-restriction`, (E2)). -/
theorem PairData.IsInterior.layerGauges {Q : PairSetting hG S} {ρ : StepRadii} (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) {P : PairData S N} (hint : P.IsInterior)
    (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) {s : PairSize} (hE : P.IsExplicit Q ρ s) {j : ℕ} (hj : j < P.j) {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ P.X) :
    LayerGauges S G Q.Br P.Ω j X (fun i => ρ.θ * ρ.ρ₀ i) P.U := by
  have hθ : 1 / 2 ≤ ρ.θ := hρ.half_le
  have hg1 : ρ.gaugeFactor s ≤ 1 := by cases s with
    | strict => exact hρ.lt_one.le
    | large => exact le_rfl
  have hg0 : 0 ≤ ρ.gaugeFactor s := by cases s with
    | strict => exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hθ
    | large => exact zero_le_one
  refine LayerGauges.deep hL (zero_le_one.trans Q.one_le_Br) hj hanti hX (fun x hx z hz => hint x (hX hx) z hz) (mul_nonneg hg0 (hρ.ρ₀_nonneg P.j))
    (mul_nonneg (by linarith only [hθ]) (hρ.ρ₀_nonneg j)) ?_ hE.1.box_top
  obtain ⟨t, ht⟩ : ∃ t, P.j - j = t + 1 := ⟨P.j - j - 1, by omega⟩
  have h1 := hρ.growth₀ j P.j hj
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hr := hρ.ρ₀_nonneg j
  rw [ht] at h1 ⊢
  have h2 : (2 : ℝ) ^ (t + 1) ≤ (S.L : ℝ) ^ (t + 1) / 14 := by
    rw [le_div_iff₀ (by norm_num), pow_succ, pow_succ]
    have h3 : (2 : ℝ) ^ t ≤ (S.L : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) t
    have h4 := mul_le_mul h3 hL' (by norm_num) (by positivity)
    linarith only [h4]
  have hp : (0 : ℝ) < (S.L : ℝ) ^ (t + 1) := pow_pos (by linarith only [hL']) _
  show ρ.gaugeFactor s * ρ.ρ₀ P.j / (S.L : ℝ) ^ (t + 1) ≤ ρ.θ * ρ.ρ₀ j
  rw [div_le_iff₀ hp]
  have h5 : ρ.gaugeFactor s * ρ.ρ₀ P.j ≤ ρ.ρ₀ P.j := mul_le_of_le_one_left (hρ.ρ₀_nonneg _) hg1
  have h6 := mul_le_mul_of_nonneg_right h2 hr
  have h7 : 1 / 2 * (ρ.ρ₀ j * (S.L : ℝ) ^ (t + 1)) ≤ ρ.θ * (ρ.ρ₀ j * (S.L : ℝ) ^ (t + 1)) := mul_le_mul_of_nonneg_right hθ (mul_nonneg hr hp.le)
  have h8 : 0 ≤ ρ.ρ₀ j * (S.L : ℝ) ^ (t + 1) := mul_nonneg hr hp.le
  linarith only [h1, h5, h6, h7, h8]

/-! ### The terms of the lower scales -/

/-- **The orbit condition reads a pair at the interior bonds only.** -/
theorem RTermFamily.OrbitMem.congr {π r : CubeGrid (SequenceAverages.N0 S)} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))}
    {ρ' : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 ρ' ϱ κ) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (h0 : R.OrbitMem r X q) {W : Set (Site (SequenceAverages.N0 S))}
    (hW : (R.sites X : Set (Site (SequenceAverages.N0 S))) ⊆ W) (h1 : ∀ μ, ∀ x ∈ bondsOf W μ, q'.1 μ x = q.1 μ x)
    (h2 : ∀ μ x, IsInteriorBond S W μ x → q'.2 μ x = q.2 μ x) : R.OrbitMem r X q' := by
  have e1 : X = X.image (1 : LatticeSymm π.num).site := by
    rw [show (1 : LatticeSymm π.num).site = id from funext LatticeSymm.one_site, Finset.image_id]
  exact h0.transport hR hX (k := 1) (one_mem _) (.inl rfl) e1 hW (σ := 1) rfl (f := id) (fun x => by
    rw [π.liftSymm_one, LatticeSymm.one_site]; rfl) h1 h2

/-- **The terms of a family are defined, with their transports, at the joined pairs of `𝔈_j(X^{∼w}; θρ)`** on interior domains (`prop:chain-membership`(ii), with
`def:other-terms`(i)); with `s = .large`, at those of `𝔈_j(X^{∼w}; ρ)`, as holds for the terms which a step creates. -/
def RTermFamily.IsDefinedOnJoined {j : ℕ} {hj : j ≤ S.k} (R : RTermFamily N (stepGrid S hj)) (r : CubeGrid (SequenceAverages.N0 S)) (Q : PairSetting hG S)
    (ρ : StepRadii) (𝓡 : Set (Root S N)) (s : PairSize := .strict) : Prop :=
  ∀ X, Cubes.IsConn X → ∀ (P : PairData S N) (F : BaseForms N S), JoinedToReal G (formedSet Q ρ 𝓡 s) (P, F) → P.IsInterior → P.IsSeparated → P.j = j →
    P.X = gset S j (Cubes.enlargeIter R.width X) → R.OrbitMem r X (P.Ub, P.J)

/-! ### The margin -/

/-- **A gauge field is regular on a margin of the width `d` about `X`** in the unit of the scale `j`, with the constant `t` (`eq:sets-in-spaces-regular`). -/
def HasMargin (hG : G.LieInput) (S : SeqDom) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (d t : ℝ) (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ∃ V : Config N (SequenceAverages.N0 S), (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S X) μ, U μ x = V μ x) ∧
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S (extSet S X d)) μ, V μ x ∈ G.carrier) ∧
    BlockHolonomies.PlaqBoundHS V (RetainedSmallField.fineSet S (extSet S X d)) (t * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2) ∧
    ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S (extSet S X d)) μ → SupportCont.Six (PlaqIn (RetainedSmallField.fineSet S (extSet S X d))) μ x →
      ‖current (SequenceAverages.a0 S : ℂ) hG V μ x‖ ≤ t / sp S.L S.k j ^ 3

/-- **The gauge fields of the roots are regular on the margins** of the interior domains of the scales `j ≥ 1` (`lem:gauge-margin`), with the widths `d_j` and the constants `t_j`. -/
def HasRegularRoots (hG : G.LieInput) (𝓡 : Set (Root S N)) (d t : ℕ → ℝ) : Prop :=
  ∀ r ∈ 𝓡, ∀ {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}, 1 ≤ j → IsBelow r.P j Ω X → (r.P.restrict j Ω X).IsInterior →
    HasMargin hG S j X (d j) (t j) r.P.U

/-- **`lem:gauge-margin`**: the formations do not change the gauge field, so that the formed pairs have the margins of the roots. -/
theorem Formed.hasMargin {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {r : Root S N} {tw : Bool} {P R : PairData S N} (h : Formed Q ρ 𝓡 r tw P R)
    {d t : ℕ → ℝ} (h𝓡 : HasRegularRoots hG 𝓡 d t) (hj : 1 ≤ P.j) (hint : P.IsInterior) : HasMargin hG S P.j P.X (d P.j) (t P.j) P.U := by
  obtain ⟨hr, hb, hU, -⟩ := h.shape
  rw [hU]
  exact h𝓡 r hr hj hb hint

/-- The bounds on the margin in the form of the conditions on the base, for a sequence whose domains of the scales above `j` are empty. -/
theorem HasMargin.baseFieldBounds {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {d t : ℝ} (ht : 0 ≤ t) (hemp : ∀ i, j < i → S.Ω i = ∅)
    {V : Config N (SequenceAverages.N0 S)}
    (h1 : BlockHolonomies.PlaqBoundHS V (RetainedSmallField.fineSet S (extSet S X d)) (t * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2))
    (h2 : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S (extSet S X d)) μ → SupportCont.Six (PlaqIn (RetainedSmallField.fineSet S (extSet S X d))) μ x →
      ‖current (SequenceAverages.a0 S : ℂ) hG V μ x‖ ≤ t / sp S.L S.k j ^ 3) :
    RetainedBaseFieldBounds (S := S) hG (RetainedSmallField.fineSet S (extSet S X d)) V t := by
  intro i hi
  have ha := SequenceAverages.a0_pos S
  have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  by_cases hij : i ≤ j
  · have hm := SeqDom.sp_mono S hij
    refine ⟨fun μ ν x hx => (h1 μ ν x ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩).trans ?_, fun μ x hx hx' h6 => (h2 μ x ⟨hx.1, hx'.1⟩ h6).trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ha.le hsi hm) 2) ht
    · exact div_le_div_of_nonneg_left ht (pow_pos hsi 3) (pow_le_pow_left₀ hsi.le hm 3)
  · have he : ∀ x, x ∉ S.toDomSeq.Ω i := fun x hx => by
      have h3 := S.mem_toDomSeq_Ω.mp hx
      rw [hemp i (by omega)] at h3
      exact h3
    exact ⟨fun μ ν x hx => absurd hx.1.2 (he _), fun μ x hx => absurd hx.2 (he _)⟩

end WilsonLoop

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump
open CoreLean.WilsonLoop (FinerIdx BaseForms pairForms FormsAnalyticAt FormsReal pairMove CubeGrid stepGrid PairData StepRadii Root JoinedToReal formedSet
  IsBelow IsMoveField HasRegularRoots)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}

namespace FluctStep

variable {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Br a₀ a₁ : ℝ} {hBr : 1 ≤ Br}

/-- **The representative of a pair with the explicit conditions on an interior domain**, with the forms of its second entry. -/
theorem stepRep_of_explicit (hR : X.SpaceRadii Br a₀ a₁) {r : ℝ} (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3)
    {Ω : ℕ → Set 𝒢.Tr} {Ub U : Config N (SequenceAverages.N0 𝒢.S)} {J : Form1 N (SequenceAverages.N0 𝒢.S)} {F : BaseForms N 𝒢.S}
    (hint : (⟨n + 1, Ω, X.gs Z, Ub, J, U⟩ : PairData 𝒢.S N).IsInterior) {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ}
    (hE : WilsonLoop.ExplicitConditions 𝒢.S G 𝒢.Q.βd Ω (n + 1) (X.gs Z) d ρ₀ ρ₁ CJ Ub J U F.A F.K F.ψ F.p) (hd : d (n + 1) * (ρ₀ (n + 1) / CJ) ≤ a₀)
    (hrep : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs Z) a₀ a₁ a₀ (innerPair (restrictPair 𝒢.S (X.gs Z) Ub J))
      (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U) (restrictForm 𝒢.S (X.gs Z) F.A)) :
    𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ (innerPair (restrictPair 𝒢.S (X.gs Z) Ub J)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U)
      (restrictForm 𝒢.S (X.gs Z) F.A) (restrK 𝒢.S (X.gs Z) F.K) (restrψ 𝒢.S (X.gs Z) F.ψ) F.p := by
  obtain ⟨_, _, _, h1⟩ := hR.exists_stepRep hBr hr hγ hrep
  have h2 := WilsonLoop.ExplicitConditions.divergenceForms (hG := hG) (P := ⟨n + 1, Ω, X.gs Z, Ub, J, U⟩) (RetainedUnit.StepGrid.four_lt 𝒢 𝒢.step.lt_k) hint hE hR.pos₀.le hd
    (U' := supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U))
    (fun μ x hx => (configValue_on 𝒢.S (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U) hx).symm)
    (J' := formValue 𝒢.S (X.gs Z) (innerPair (restrictPair 𝒢.S (X.gs Z) Ub J)).2) fun μ x hx => (formValue_on 𝒢.S _ hx.1).trans (ite_eq_left hx)
  refine ⟨hrep, h1.boxes, h2.congr_forms X.two_lt (restrK_agree F.K) (restrψ_agree F.ψ), fun μ ν x => ?_⟩
  unfold restrK
  by_cases hp : μ ≠ ν ∧ LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ ν x
  · rw [ite_eq_left hp, ite_eq_left ⟨Ne.symm hp.1, RetainedSmallField.plaqIn_swap hp.2⟩]
    exact hE.K_skew μ ν x hp.1 hp.2
  · have hp' : ¬ (ν ≠ μ ∧ LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) ν μ x) := fun h' =>
      hp ⟨Ne.symm h'.1, RetainedSmallField.plaqIn_swap h'.2⟩
    rw [ite_eq_right hp, ite_eq_right hp', neg_zero]

/-- **The family of a joined pair of the scale `n + 1`**, if the pairs with its label and its gauge field have representatives (`exists_joined_family`). -/
theorem PairFam.exists_of_joined (hR : X.SpaceRadii Br a₀ a₁) {r : ℝ} (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3)
    (hc : G.carrier ≤ G.complexified) (hL : 28 ≤ 𝒢.S.L) (hM : 1 ≤ 𝒢.S.mM) {ρs : StepRadii} (hρ : ρs.IsValid N 𝒢.S.L) {𝓡 : Set (Root 𝒢.S N)}
    {p : PairData 𝒢.S N × BaseForms N 𝒢.S} (h : JoinedToReal G (formedSet 𝒢.Q ρs 𝓡 .large) p) (hint : p.1.IsInterior) (hsep : p.1.IsSeparated)
    (hj : p.1.j = n + 1) (hX : p.1.X = X.gs Z) (ha : ρs.ρ₀ (n + 1) / ρs.CJ ≤ a₀)
    (hrep : ∀ p' ∈ formedSet 𝒢.Q ρs 𝓡 .large, p'.1.j = p.1.j → p'.1.Ω = p.1.Ω → p'.1.X = p.1.X → p'.1.U = p.1.U →
      PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs Z) a₀ a₁ a₀ (innerPair (restrictPair 𝒢.S (X.gs Z) p'.1.Ub p'.1.J))
        (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) p.1.U) (restrictForm 𝒢.S (X.gs Z) p'.2.A))
    {Λ ts : ℝ} {ϱ : Fin (n + 1) → ℝ} {P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le 𝒢.Q.βd κ Λ ϱ} {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)}
    (hdef : ∀ i ∈ P.T, (P.R i.1).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans 𝒢.step.lt_k.le) (rg i.1) 𝒢.Q ρs 𝓡) (hts : ts ≤ ρs.ρ₂ n)
    (hcl : ∀ j, 1 ≤ j → j ≤ n → WilsonLoop.IsPairClass G fun X => (𝒞.T j).dom.arg X)
    (harg : PairArgs 𝒢.OD 𝒞.T (X.gs Z) (restrictPair 𝒢.S (X.gs Z) p.1.Ub p.1.J) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) p.1.U)) :
    ∃ f : X.PairFam Z, f.IsFormed P rg ts hBr a₀ a₁ ∧ f.q Complex.I = innerPair (restrictPair 𝒢.S (X.gs Z) p.1.Ub p.1.J) := by
  obtain ⟨⟨j, Ω, Y, Ub, J, U⟩, F⟩ := p
  obtain rfl : j = n + 1 := hj
  obtain rfl : Y = X.gs Z := hX
  have hanti : ∀ i < n + 1, Ω (i + 1) ⊆ Ω i := hsep.anti
  have hρ₂ : 0 ≤ ρs.ρ₂ n := mul_nonneg hρ.c_nonneg (hρ.ρ₀_nonneg n)
  obtain ⟨Pz, Fz, hP, hF, h1, h2, h3, h4⟩ := h
  refine ⟨⟨restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U, fun z => innerPair (restrictPair 𝒢.S (X.gs Z) (Pz z).Ub (Pz z).J),
    fun z => restrictForm 𝒢.S (X.gs Z) (Fz z).A, fun z => restrK 𝒢.S (X.gs Z) (Fz z).K, fun z => restrψ 𝒢.S (X.gs Z) (Fz z).ψ, fun z => (Fz z).p⟩,
    ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_, fun y hy i hi hiZ H hH hb => ?_⟩, by show innerPair (restrictPair 𝒢.S (X.gs Z) (Pz Complex.I).Ub (Pz Complex.I).J) = _; rw [hP]⟩
  · -- the arguments
    show PairArgs 𝒢.OD 𝒞.T (X.gs Z) (innerPair (restrictPair 𝒢.S (X.gs Z) (Pz Complex.I).Ub (Pz Complex.I).J)) _
    rw [hP]
    exact WilsonLoop.pairArgs_innerPair hcl Set.Subset.rfl harg
  · -- the representatives
    obtain ⟨e1, e2, e3, e4⟩ := h1 (y * Complex.I)
    have hm := h4 y hy
    have hq := hrep _ hm e1 e2 e3 e4
    have hE := hm.2
    show 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ (innerPair (restrictPair 𝒢.S (X.gs Z) (Pz (y * Complex.I)).Ub (Pz (y * Complex.I)).J)) _ _ _ _ _
    simp only at e1 e2 e3 e4 hE
    rw [e1, e2, e3, e4] at hE
    refine stepRep_of_explicit hR hr hγ (Ω := Ω) (fun x hx z hz => hint x hx z hz) hE ?_ hq
    exact (mul_le_of_le_one_left (div_nonneg (hρ.ρ₀_nonneg _) (by linarith only [hρ.one_le_CJ])) (hρ.factor_mem .large le_rfl).2).trans ha
  · -- the holomorphy of the forms
    obtain ⟨-, -, a3⟩ := h2 y hy
    have hsp := fun z => WilsonLoop.pairForms_restrict 𝒢.S (X.gs Z) (Fz z)
    exact ⟨fun μ x hx => (a3.A μ x hx).congr (Filter.Eventually.of_forall fun z => ((hsp z).1 μ x hx).symm),
      fun μ ν x hne hx => (a3.K μ ν x hne hx).congr (Filter.Eventually.of_forall fun z => ((hsp z).2.1 μ ν x hne hx).symm),
      fun x hx => (a3.ψ x hx).congr (Filter.Eventually.of_forall fun z => ((hsp z).2.2.1 x hx).symm),
      fun μ x hx => (a3.p μ x hx).congr (Filter.Eventually.of_forall fun z => ((hsp z).2.2.2 μ x hx).symm), fun _ _ _ => analyticAt_const⟩
  · -- the real parameters
    filter_upwards [h3] with s hs
    obtain ⟨b1, b2, b3, b4⟩ := WilsonLoop.pairForms_restrict 𝒢.S (X.gs Z) (Fz s)
    exact ⟨fun μ x hx => Set.mem_of_eq_of_mem (b1 μ x hx) (hs.2.A μ x hx), fun μ ν x hne hx => Set.mem_of_eq_of_mem (b2 μ ν x hne hx) (hs.2.K μ ν x hne hx),
      fun x hx => Set.mem_of_eq_of_mem (b3 x hx) (hs.2.ψ x hx), fun μ x hx => Set.mem_of_eq_of_mem (b4 μ x hx) (hs.2.p μ x hx), fun _ _ _ => G.zero_mem_lie⟩
  · -- the moved pairs
    show (P.R i.1).OrbitMem (rg i.1) i.2 (pairMove hG (pairConfig 𝒢.S (innerPair (restrictPair 𝒢.S (X.gs Z) (Pz (y * Complex.I)).Ub (Pz (y * Complex.I)).J)),
      formValue 𝒢.S (X.gs Z) (innerPair (restrictPair 𝒢.S (X.gs Z) (Pz (y * Complex.I)).Ub (Pz (y * Complex.I)).J)).2) H)
    have hs := JoinedToReal.segment (G := G) (p := (⟨n + 1, Ω, X.gs Z, Ub, J, U⟩, F)) h1 h2 h3 h4 hy
    obtain ⟨e1, e2, e3, e4⟩ := h1 (y * Complex.I)
    have hexp := (h4 y hy).1
    generalize Pz (y * Complex.I) = P' at hs e1 e2 e3 e4 hexp ⊢
    obtain ⟨j', Ω', Y', Ub', J', U'⟩ := P'
    obtain rfl : j' = n + 1 := e1
    obtain rfl : Ω' = Ω := e2
    obtain rfl : Y' = X.gs Z := e3
    obtain rfl : U' = U := e4
    obtain ⟨𝔘, r', hB, -⟩ := P.bounded i hi
    have hin : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
    have hdom : i.dom ⊆ X.gs Z := CreatedInput.dom_subset hiZ
    have hfs : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := preimage_mono hdom
    obtain ⟨Y, hY⟩ : ∃ Y : Set 𝒢.Tr, Y = gset 𝒢.S i.1 (WilsonLoop.Cubes.enlargeIter (P.R i.1).width i.2) := ⟨_, rfl⟩
    have hYd : Y ⊆ i.dom := hY ▸ gset_mono (WilsonLoop.Cubes.enlargeIter_mono_left (by rcases hB.width_eq with h | h <;> omega) _)
    have hYZ : Y ⊆ X.gs Z := hYd.trans hdom
    obtain ⟨r₁, tw, R, hin', -⟩ := hexp
    have hgauge := WilsonLoop.PairData.IsInterior.layerGauges (Q := 𝒢.Q) hL hρ (P := ⟨n + 1, Ω', X.gs Z, Ub', J', U'⟩) hint hanti hin'.explicit
      (show (i.1 : ℕ) < n + 1 from i.1.2) hYZ
    have hN4 := RetainedUnit.StepGrid.four_lt 𝒢 𝒢.step.lt_k
    have hN : 4 * (𝒢.S.L ^ n + 2) < SequenceAverages.N0 𝒢.S := by
      have h3 : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
      omega
    have hF' : FieldBounds 𝒢.S i.dom n U' 𝒢.Q.βd ts H := hb.congr_config hN fun μ x hx =>
      configValue_on 𝒢.S (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U') ⟨hfs hx.1, hfs hx.2⟩
    have hmf : IsMoveField 𝒢.Q n Y U' (ρs.ρ₂ n) H 0 :=
      WilsonLoop.IsMoveField.of_form hρ₂ hH (WilsonLoop.FieldBounds.restrict_set hYd 𝒢.Q.βd_pos.le (hF'.mono_h hts))
    have hmv := JoinedToReal.move_formedSet hc hL hM hρ (p := (⟨n + 1, Ω', X.gs Z, Ub', J', U'⟩, Fz (y * Complex.I))) ⟨hsep.zero, hsep.sep⟩ 𝒢.step.lt_k rfl hin hs (Ω := Ω') (X := Y)
      ⟨hin.trans (Nat.le_succ n), hsep.zero, fun l hl => hanti l (by omega), fun _ _ => subset_rfl, hYZ⟩ hgauge hmf
    have ho := hdef i hi i.2 (WilsonLoop.Cubes.mem_domains.1 (P.mem i hi).1) _ _ hmv
      (hint.restrict hanti (hin.trans (Nat.le_succ n)) hYZ) ⟨hsep.zero, fun l (hl : l < i.1) => hsep.sep l (hl.trans i.1.2)⟩ rfl hY
    have hag := WilsonLoop.pairMove_agree (hG := hG) (S := 𝒢.S) (X := i.dom) (q := (Ub', J'))
      (q' := (pairConfig 𝒢.S (innerPair (restrictPair 𝒢.S (X.gs Z) Ub' J')), formValue 𝒢.S (X.gs Z) (innerPair (restrictPair 𝒢.S (X.gs Z) Ub' J')).2))
      (fun μ x hx => (configValue_on 𝒢.S (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) Ub') ⟨hfs hx.1, hfs hx.2⟩).symm)
      (fun μ x hx => ((formValue_on 𝒢.S (innerPair (restrictPair 𝒢.S (X.gs Z) Ub' J')).2 ⟨hfs hx.1.1, hfs hx.1.2⟩).trans
        (ite_eq_left (isInteriorBond_mono hfs hx))).symm) H
    refine ho.congr hB (P.mem i hi).1 (W := RetainedSmallField.fineSet 𝒢.S i.dom) hB.sites_subset (fun μ x hx => (hag.1 μ x hx).symm.trans ?_)
      fun μ x hx => (hag.2 μ x hx).symm
    show expMul (PairConcrete.aC 𝒢.S) H Ub' μ x = MovedPlaquette.move Ub' H (SequenceAverages.a0 𝒢.S) μ x
    rw [DirectAction.move_eq_expMul]

/-- **`lem:sets-in-spaces` for the step**: a joined pair of `𝔈_{n+1}(X; ρ)` on the union `X` of the cubes of `Z` is a member of a family of pairs of the step, for
radii which satisfy `eq:sets-in-spaces` with the constants of `lem:regular-membership`. -/
theorem exists_joined_family [CompactSpace G.carrier] (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hR₀ : 28 ≤ R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}
      {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Br a₀ a₁ : ℝ} {hBr : 1 ≤ Br}, Z ⊆ X.ΛF → X.SpaceRadii Br a₀ a₁ → ∀ {r : ℝ}, G.IsLogRadius r →
      𝔫.γ ≤ Real.log (1 + r) / 3 → 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb → 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM → m₁ ≤ 𝒢.S.mM → 1 ≤ 𝒢.S.mM →
      𝒢.S.L * (R₁ * 𝒢.S.L ^ m₁) ≤ 𝒢.S.L ^ 𝒢.S.mM →
    ∀ {ρs : StepRadii}, ρs.IsValid N 𝒢.S.L → ∀ {t : ℕ → ℝ}, 0 < t (n + 1) → 0 < ρs.ρ₁ (n + 1) →
      -- the conditions `eq:sets-in-spaces`
      20 * (𝒢.S.L : ℝ) ^ 4 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * t (n + 1) ≤ c₅ → (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (t (n + 1) + ρs.ρ₁ (n + 1)) ≤ cdl →
      Real.sqrt N * t (n + 1) ≤ 1 / 512 → ρs.ρ₁ (n + 1) ≤ 1 / 512 → Crm * (t (n + 1) + ρs.ρ₁ (n + 1)) ≤ a₀ → ρs.ρ₁ (n + 1) ≤ a₁ →
      ρs.ρ₀ (n + 1) / ρs.CJ ≤ a₀ →
      -- the pair
    ∀ {𝓡 : Set (Root 𝒢.S N)}, HasRegularRoots hG 𝓡 (fun j => (R₁ * 𝒢.S.L ^ m₁ : ℕ) * sp 𝒢.S.L 𝒢.S.k j) t →
    ∀ {p : PairData 𝒢.S N × BaseForms N 𝒢.S}, JoinedToReal G (formedSet 𝒢.Q ρs 𝓡 .large) p → p.1.IsInterior → p.1.IsSeparated → p.1.j = n + 1 → p.1.X = X.gs Z →
      -- the terms of the lower scales
    ∀ {Λ ts : ℝ} {ϱ : Fin (n + 1) → ℝ} {P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le 𝒢.Q.βd κ Λ ϱ} {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)},
      (∀ i ∈ P.T, (P.R i.1).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans 𝒢.step.lt_k.le) (rg i.1) 𝒢.Q ρs 𝓡) → ts ≤ ρs.ρ₂ n →
      -- the classes of the old regular terms
      (∀ j, 1 ≤ j → j ≤ n → WilsonLoop.IsPairClass G fun X => (𝒞.T j).dom.arg X) →
      PairArgs 𝒢.OD 𝒞.T (X.gs Z) (restrictPair 𝒢.S (X.gs Z) p.1.Ub p.1.J) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) p.1.U) →
      ∃ f : X.PairFam Z, f.IsFormed P rg ts hBr a₀ a₁ ∧ f.q Complex.I = innerPair (restrictPair 𝒢.S (X.gs Z) p.1.Ub p.1.J) := by
  obtain ⟨c₅, cdl, Crm, _, hc₅, hcdl, hCrm, -, hreg⟩ := regular_membership G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, hc₅, hcdl, hCrm, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X Z Br a₀ a₁ hBr hZ hR r hr hγ hϱ hmc hm₁ hM hRM ρs hρ t ht hρ₁ n1 n2 n3 n4 n5 n6 n7 𝓡 h𝓡 p h hint hsep
    hj hX Λ ts ϱ P rg hdef hts hcl harg
  have hL : 28 ≤ 𝒢.S.L := 𝒢.L_eq ▸ hR₀
  have hc : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  refine PairFam.exists_of_joined hR hr hγ hc hL hM hρ h hint hsep hj hX n7 ?_ hdef hts hcl harg
  rintro ⟨⟨j', Ω', Y', Ub', J', U'⟩, F'⟩ hp' e1 e2 e3 e4
  obtain ⟨⟨j, Ω, Y, Ub, J, U⟩, F⟩ := p
  obtain rfl : j = n + 1 := hj
  obtain rfl : Y = X.gs Z := hX
  obtain rfl : j' = n + 1 := e1
  obtain rfl : Ω' = Ω := e2
  obtain rfl : Y' = X.gs Z := e3
  obtain rfl : U' = U := e4
  obtain ⟨⟨r₁, tw, R, hin, -⟩, hE⟩ := hp'
  obtain ⟨V, v1, v2, v3, v4⟩ := hin.formed.hasMargin h𝓡 (Nat.succ_pos n) hint
  have hs := Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos (n + 1)
  have hd1 : ρs.factor .large (n + 1) (n + 1) ≤ 1 := (hρ.factor_mem .large le_rfl).2
  have hint' : (⟨n + 1, Ω', X.gs Z, Ub', J', U'⟩ : PairData 𝒢.S N).IsInterior := hint
  have hUv : ∀ μ x, (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) →
      U' μ x = supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U') μ x := fun μ x hx =>
    (configValue_on 𝒢.S (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U') hx).symm
  have hAv : ∀ μ x, (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) → formValue 𝒢.S (X.gs Z) (restrictForm 𝒢.S (X.gs Z) F'.A) μ x = F'.A μ x := fun μ x hx =>
    formValue_on 𝒢.S (restrictForm 𝒢.S (X.gs Z) F'.A) hx
  have hmcM : (𝒢.Q.withBr Br hBr).mc ≤ 𝒢.S.mM := by
    show 𝒢.Q.mc ≤ 𝒢.S.mM
    refine (Nat.pow_le_pow_iff_right (show 1 < 𝒢.S.L by omega)).1 (le_trans ?_ hmc)
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine (hreg 𝒢.S (𝒢.Q.withBr Br hBr) 𝒢.L_eq 𝒢.numbers.P_eq hϱ 𝒢.step.sep hmcM hmc hm₁ hRM 𝒢.step.lt_k (X.gs Z) (X.sub_omega hZ) (γ₀ := a₀) ht hρ₁ n1 n2 n3 n4
    (innerPair (restrictPair 𝒢.S (X.gs Z) Ub' J')) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U') (restrictForm 𝒢.S (X.gs Z) F'.A) V
    (fun μ x hx hx' => v2 μ x ⟨hx, hx'⟩) (WilsonLoop.HasMargin.baseFieldBounds ht.le (fun i hi => 𝒢.step.empty i hi) v3 v4)
    (fun b => v1 b.val.1 b.val.2 b.2) (fun b => hE.form_mem b.val.1 b.val.2 b.2) ?_ ?_ (fun b => ?_) ?_ fun b => hE.rep b.val.1 b.val.2 b.2).2 a₀ a₁ a₀ n5 n6 le_rfl
  · refine (le_div_iff₀' hs).1 ((supOn_le_iff (div_nonneg hρ₁.le hs.le)).2 fun q hq => (le_div_iff₀' hs).2 ?_)
    rw [hAv q.1 q.2 hq]
    exact (hE.form_sup _ q.2 (hint'.inLayer hq.1) q.1 hq).trans (mul_le_of_le_one_left hρ₁.le hd1)
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((supOn_le_iff (div_nonneg hρ₁.le (pow_pos hs 2).le)).2 fun q hq => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    have e : Transports.gradU (PairConcrete.aC 𝒢.S) (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z))
        (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U')) (formValue 𝒢.S (X.gs Z) (restrictForm 𝒢.S (X.gs Z) F'.A)) (q.1, q.2.1) q.2.2 =
        Transports.gradU (PairConcrete.aC 𝒢.S) U' F'.A (q.1, q.2.1) q.2.2 := by
      show Dfw _ _ q.1 (formValue 𝒢.S (X.gs Z) (restrictForm 𝒢.S (X.gs Z) F'.A) q.2.1) q.2.2 = Dfw _ U' q.1 (F'.A q.2.1) q.2.2
      unfold Dfw
      rw [← hUv q.1 q.2.2 ⟨hq.1, hq.2.1⟩, hAv q.2.1 q.2.2 ⟨hq.1, hq.2.2.1⟩, hAv q.2.1 _ ⟨hq.2.1, hq.2.2.2⟩]
    exact (mul_le_mul_of_nonneg_left (congrArg norm e).le (pow_pos hs 2).le).trans
      ((hE.form_grad _ q.2.2 (hint'.inLayer hq.1) q.1 q.2.1 hq).trans (mul_le_of_le_one_left hρ₁.le hd1))
  · show (if InnerBond b then _ else (0 : Matrix (Fin N) (Fin N) ℂ)) ∈ G.lieC
    split_ifs with hb
    · exact hE.second_mem hG hc hb
    · exact (G.lieCSubmodule hG).zero_mem
  · exact ⟨hR.pos₀.le, _, _, _, WilsonLoop.ExplicitConditions.divergenceForms (hG := hG) (P := ⟨n + 1, Ω', X.gs Z, Ub', J', U'⟩) (RetainedUnit.StepGrid.four_lt 𝒢 𝒢.step.lt_k) hint'
      hE hR.pos₀.le ((mul_le_of_le_one_left (div_nonneg (hρ.ρ₀_nonneg _) (by linarith only [hρ.one_le_CJ])) hd1).trans n7) hUv
      fun μ x hx => (formValue_on 𝒢.S (innerPair (restrictPair 𝒢.S (X.gs Z) Ub' J')).2 hx.1).trans (ite_eq_left hx)⟩

end FluctStep

end WalkFamilies

end CoreLean

end
