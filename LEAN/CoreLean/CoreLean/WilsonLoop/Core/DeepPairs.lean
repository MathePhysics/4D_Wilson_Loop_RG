module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.JoinedPairs

@[expose] public section

/-!
# The pairs of the sets with the constant radii, with their forms

Core (`BALABAN_CORE.tex`), `def:derived-terms`, `prop:deep-membership`, `lem:minimiser-moves`. The conditions on the pairs are imposed on the whole family which joins a
pair to real pairs, and the family carries the forms of the explicit conditions.

* `IsDeepPair`: the pairs of `𝔈°_m(X; ρ̄)` with their forms; `JoinedToReal.restrict_formedSet`: `prop:deep-membership` for joined pairs.
* `ExplicitConditions.move_own`: a move at the scale of the pair itself, over a pair whose numbers are at most a fourth of the radii.
* `ExplicitConditions.isOfSize`: the size of the second entry of a pair on an interior domain.
* `ExplicitConditions.hermitian`: the Hermitian parts of the forms of a pair with a real second entry.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The pair `p.1` belongs to `𝔈°_m(X; ρ̄)` with the forms `p.2`**, on an interior domain. -/
structure IsDeepPair (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (m : ℕ) (X : Set (Tor (ellT S.L S.mT)))
    (p : PairData S N × BaseForms N S) : Prop where
  formed : ∃ r tw R, DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw p.1 R ∧ r.HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG p
  gauges : LayerGauges S G Q.Br p.1.Ω p.1.j p.1.X (fun i => (ρ.const r₀ r₁ c).gaugeFactor .large * (ρ.const r₀ r₁ c).ρ₀ i) p.1.U
  forms : ExplicitConditions S G Q.βd p.1.Ω p.1.j p.1.X ((ρ.const r₀ r₁ c).factor .large p.1.j) (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁
    (ρ.const r₀ r₁ c).CJ p.1.Ub p.1.J p.1.U p.2.A p.2.K p.2.ψ p.2.p
  interior : p.1.IsInterior
  separated : p.1.IsSeparated
  scale : p.1.j = m
  set : p.1.X = X

variable {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ 𝓒 : Set (Root S N)} {m : ℕ} {X : Set (Tor (ellT S.L S.mT))}

theorem IsDeepPair.explicit {p : PairData S N × BaseForms N S} (h : IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p) : p.1.IsExplicit Q (ρ.const r₀ r₁ c) .large :=
  ⟨h.gauges, _, _, _, _, h.forms⟩

/-- **`prop:deep-membership` for joined pairs**: the restriction to a scale `j` with `j + D ≤ m` is joined within `𝔈_j(Y; θρ)`. -/
theorem JoinedToReal.restrict_formedSet (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) {Dj j₀ j : ℕ}
    (hD : IsDeepRadii S ρ r₀ r₁ c Dj j₀) (h𝓡 : IsRootClass Q ρ 𝓡 𝓒) (h𝓡₀ : AreDeepRoots 𝓡 𝓡₀ Dj j₀) {p : PairData S N × BaseForms N S}
    (h : JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} p) {Y : Set (Tor (ellT S.L S.mT))} (hY : Y ⊆ X) (hj : j₀ ≤ j) (hjD : j + Dj ≤ m) :
    JoinedToReal G (formedSet Q ρ 𝓡 .strict) (p.1.restrict j p.1.Ω Y, p.2) := by
  refine h.restrict (by rw [h.mem.set]; exact hY) fun p' hp' _ e2 _ _ => ?_
  obtain ⟨r, tw, R, hF, hB⟩ := hp'.formed
  have hY' : Y ⊆ p'.1.X := by rw [hp'.set]; exact hY
  have hjD' : j + Dj ≤ p'.1.j := by rw [hp'.scale]; exact hjD
  obtain ⟨r', hW, -, hin⟩ := hF.restrict_inSet hComplex hL hρ hD h𝓡 h𝓡₀ hp'.explicit hp'.interior hY' hj hjD'
  rw [← e2]
  exact ⟨⟨r', tw, _, hin, hB.deep Q.βd_pos.le hρ hD hF.label.1 hF.label.2 hp'.interior hY' hj hjD' hW⟩, hp'.forms.deep_interior Q.βd_pos.le hρ hD hF.label.1 hF.label.2 hp'.interior hY' hj hjD'⟩

/-! ### Pairs on an interior domain -/

/-- All sites of an interior domain lie in the layer of the scale of the pair. -/
theorem PairData.IsInterior.inLayer {P : PairData S N} (hint : P.IsInterior) {x : Fine} (hx : x ∈ fineSet S P.X) : InLayer S P.Ω P.j P.j x :=
  ⟨le_rfl, hint _ hx _ (by rw [dist_self]; have := Lattices.sp_pos (k := S.k) S.Lpos P.j; positivity), fun h => absurd h (lt_irrefl _)⟩

/-- The restriction of a pair on an interior domain to a lower scale is a pair on an interior domain. -/
theorem PairData.IsInterior.restrict {P : PairData S N} (hint : P.IsInterior) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) {j : ℕ} (hj : j ≤ P.j)
    {Y : Set (Tor (ellT S.L S.mT))} (hY : Y ⊆ P.X) : (P.restrict j P.Ω Y).IsInterior := fun x hx z hz => by
  have hsub : ∀ t, j + t ≤ P.j → P.Ω (j + t) ⊆ P.Ω j := fun t => by
    induction t with
    | zero => exact fun _ => subset_rfl
    | succ t ih => exact fun ht => (hanti (j + t) (by omega)).trans (ih (by omega))
  have h2 := hsub (P.j - j) (by omega)
  rw [show j + (P.j - j) = P.j by omega] at h2
  exact h2 (hint x (hY hx) z (hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sp_mono S hj) (by positivity)) (by norm_num))))

/-- **The size of the second entry** of a pair with the explicit conditions on an interior domain. -/
theorem ExplicitConditions.isOfSize {βd : ℝ} {P : PairData S N} (hN : 4 * (S.L ^ P.j + 2) < SequenceAverages.N0 S) (hint : P.IsInterior) {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {F : BaseForms N S}
    (hq : ExplicitConditions S G βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U F.A F.K F.ψ F.p) {γ : ℝ} (hγ : 0 ≤ γ) (hd : d P.j * (ρ₀ P.j / CJ) ≤ γ) :
    IsOfSize S hG βd P.X P.U P.j γ P.J := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos P.j
  have h2 : 0 ≤ γ / sp S.L S.k P.j ^ 2 := by positivity
  have h3 : 0 ≤ γ / sp S.L S.k P.j ^ 3 := by positivity
  refine ⟨hγ, F.K, F.ψ, F.p, hq.K_mem, hq.ψ_mem, hq.p_mem, hq.second, ?_, ?_, ?_, ?_, ?_, hq.K_skew⟩
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((supOn_le_iff h2).2 fun q hq' => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    exact (hq.K_sup _ q.2.2 (hint.inLayer hq'.2.1) q.1 q.2.1 hq'.1 hq'.2).trans hd
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((holderNormOn_le_iff h2).2 fun q x x' Γ hb hx hd' hs' => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    have hx0 : x ∈ fineSet S P.X := by
      have h4 := hb.2 (corner_mem_pairBox_left S (squareOffsets_nonempty q.1 q.2) (o := 0) (by simp [squareOffsets]) (fun κ => by simp) (by omega) x x')
      rwa [offSite_zero] at h4
    exact (hq.K_holder _ x (hint.inLayer hx0) q.1 q.2 x' Γ hb.1 hb.2 hx hd' hs').trans hd
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((supOn_le_iff h2).2 fun x hx => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    exact (hq.ψ_sup _ x (hint.inLayer hx) hx).trans hd
  · refine (le_div_iff₀' (pow_pos hs 2)).1 ((holderNormOn_le_iff h2).2 fun q x x' Γ hb hx hd' hs' => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    exact (hq.ψ_holder _ x (hint.inLayer (sites_of_box hb (by omega)).1) x' Γ hb hx hd' hs').trans hd
  · refine (le_div_iff₀' (pow_pos hs 3)).1 ((supOn_le_iff h3).2 fun q hq' => (le_div_iff₀' (pow_pos hs 3)).2 ?_)
    exact (hq.p_sup _ q.2 (hint.inLayer hq'.1.1) q.1 hq').trans hd

/-- **The Hermitian parts of the forms** satisfy the explicit conditions, for a real second entry. -/
theorem ExplicitConditions.hermitian (hG : G.LieInput) {βd : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ}
    {Ub : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)} {F : BaseForms N S}
    (hq : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U F.A F.K F.ψ F.p) (hJ : ∀ μ x, J μ x ∈ G.lie) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U F.A (fun μ ν y => matLine (F.K μ ν y) 0) (fun y => matLine (F.ψ y) 0) (fun μ y => matLine (F.p μ y) 0) := by
  have hU := hq.real_mem
  have hhol : ∀ γ : List (Bond (SequenceAverages.N0 S)), U.hol γ ∈ G.carrier := fun γ => hol_mem_G G fun t _ => val_mem_G G hU t
  have hgo : ∀ {k i : ℕ} {a b : ℝ}, a ≤ b → sp S.L S.k i ^ k * a ≤ sp S.L S.k i ^ k * b := fun hab =>
    mul_le_mul_of_nonneg_left hab (pow_pos (Lattices.sp_pos (k := S.k) S.Lpos _) _).le
  exact { hq with
    K_mem := fun μ ν x hne hx => matLine_mem hG (hq.K_mem μ ν x hne hx) 0
    ψ_mem := fun x hx => matLine_mem hG (hq.ψ_mem x hx) 0
    p_mem := fun μ x hx => matLine_mem hG (hq.p_mem μ x hx) 0
    K_skew := fun μ ν x hne hx => by
      show matLine (F.K ν μ x) 0 = -matLine (F.K μ ν x) 0
      rw [hq.K_skew μ ν x hne hx, matLine_neg]
    second := fun μ x hx => by
      rw [matLine_Ds2 hU, matLine_D0 hU, ← matLine_add, ← matLine_add, ← hq.second μ x hx, matLine_zero (hJ μ x)]
    K_sup := fun i x hi μ ν hne hx => (hgo (norm_matLine_zero_le _)).trans (hq.K_sup i x hi μ ν hne hx)
    K_holder := fun i x hi μ ν x' Γ hne hb hx hd hs => by
      refine (hgo (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans (hq.K_holder i x hi μ ν x' Γ hne hb hx hd hs)
      rw [← matLine_Ad (hhol Γ), ← matLine_sub]
      exact norm_matLine_zero_le _
    ψ_sup := fun i x hi hx => (hgo (norm_matLine_zero_le _)).trans (hq.ψ_sup i x hi hx)
    ψ_holder := fun i x hi x' Γ hb hx hd hs => by
      refine (hgo (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans (hq.ψ_holder i x hi x' Γ hb hx hd hs)
      rw [← matLine_Ad (hhol Γ), ← matLine_sub]
      exact norm_matLine_zero_le _
    p_sup := fun i x hi μ hx => (hgo (norm_matLine_zero_le _)).trans (hq.p_sup i x hi μ hx) }

/-- **A move at the scale of the pair itself**, over a pair on an interior domain whose numbers are at most a fourth of the radii. The sequence of the pair is
continued by the empty set, and the step from the next scale applies. -/
theorem ExplicitConditions.move_own (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) (Q : PairSetting hG S) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM)
    (hρ : ρ.IsValid N S.L) {P : PairData S N} (hk : P.j ≤ S.k) (hsep : P.IsSeparated) (hint : P.IsInterior) {F : BaseForms N S}
    (hq : ExplicitConditions S G Q.βd P.Ω P.j P.X (fun _ => 1 / 4) ρ.ρ₀ ρ.ρ₁ ρ.CJ P.Ub P.J P.U F.A F.K F.ψ F.p) {A : Form1 N (SequenceAverages.N0 S)}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q P.j P.X P.U (ρ.ρ₂ P.j) A ψ') :
    ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ (P.move hG P.j P.Ω P.X A ψ').Ub (P.move hG P.j P.Ω P.X A ψ').J P.U
      (F.move hG P.Ub P.U A ψ').A (F.move hG P.Ub P.U A ψ').K (F.move hG P.Ub P.U A ψ').ψ (F.move hG P.Ub P.U A ψ').p := by
  classical
  obtain ⟨ΩY, hΩY⟩ : ∃ ΩY : ℕ → Set (Tor (ellT S.L S.mT)), ΩY = fun i => if i ≤ P.j then P.Ω i else ∅ := ⟨_, rfl⟩
  have hY : ∀ i ≤ P.j, ΩY i = P.Ω i := fun i hi => by rw [hΩY]; exact ite_eq_left hi
  have hYe : ΩY (P.j + 1) = ∅ := by rw [hΩY]; exact ite_eq_right (by omega)
  have hf : 1 / 4 ≤ layerFactorPlus ρ.θ ρ.β (P.j + 1) P.j := by
    have h1 : layerFactor ρ.β (P.j + 1) P.j = 1 - ρ.β / 2 := by
      show 1 - ρ.β * (1 - (2⁻¹ : ℝ) ^ (P.j + 1 - P.j)) = _
      rw [Nat.add_sub_cancel_left, pow_one]; ring
    have h2 : 0 ≤ min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β)) * (2⁻¹ : ℝ) ^ (P.j + 1 - P.j) :=
      mul_nonneg (le_min (div_nonneg (mul_nonneg hρ.β_nonneg (by linarith only [hρ.half_le])) zero_le_two)
        (mul_nonneg (by linarith only [hρ.lt_one]) (by linarith only [hρ.β_le]))) (by positivity)
    have h3 := mul_le_mul hρ.half_le (show (7 / 8 : ℝ) ≤ 1 - ρ.β / 2 by linarith only [hρ.β_le]) (by norm_num) (by linarith only [hρ.half_le])
    unfold layerFactorPlus
    rw [h1]
    linarith only [h2, h3]
  -- the conditions for the continued sequence
  have key : ∀ {t : ℕ → ℝ}, (∀ i, 0 ≤ t i) → LayerLe P.Ω ΩY P.j (P.j + 1) P.X (fun i => (fun _ => (1 / 4 : ℝ)) i * t i)
      fun i => layerFactorPlus ρ.θ ρ.β (P.j + 1) i * t i := fun {t} ht x hx l m' hl hm => by
    have h1 := hint.inLayer (show x ∈ fineSet S P.X from hx)
    have em : m' = P.j := by
      by_contra hc
      have hlt : m' < P.j := lt_of_le_of_ne hm.le hc
      have hsub : ∀ t, m' + 1 + t ≤ P.j → P.Ω (m' + 1 + t) ⊆ P.Ω (m' + 1) := fun t => by
        induction t with
        | zero => exact fun _ => subset_rfl
        | succ t ih => exact fun h => Subset.trans (fun y hy => hsep.sep (m' + 1 + t) (by omega) y hy y (by
            rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos (k := S.k) S.Lpos _).le)) (ih (by omega))
      have h2 := hsub (P.j - (m' + 1)) (by omega)
      rw [show m' + 1 + (P.j - (m' + 1)) = P.j by omega] at h2
      exact hm.notMem hlt (h2 h1.mem)
    have el : l = P.j := by
      have h2 : l ≤ P.j := by
        by_contra hc
        have h3 : l = P.j + 1 := by have := hl.le; omega
        have h4 := hl.mem
        rw [h3, hYe] at h4
        exact h4
      by_contra hc
      have hlt : l < P.j := lt_of_le_of_ne h2 hc
      have h3 := hl.notMem (by omega)
      rw [hY (l + 1) (by omega)] at h3
      have hsub : ∀ t, l + 1 + t ≤ P.j → P.Ω (l + 1 + t) ⊆ P.Ω (l + 1) := fun t => by
        induction t with
        | zero => exact fun _ => subset_rfl
        | succ t ih => exact fun h => Subset.trans (fun y hy => hsep.sep (l + 1 + t) (by omega) y hy y (by
            rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos (k := S.k) S.Lpos _).le)) (ih (by omega))
      have h4 := hsub (P.j - (l + 1)) (by omega)
      rw [show l + 1 + (P.j - (l + 1)) = P.j by omega] at h4
      exact h3 (h4 h1.mem)
    subst em
    rw [el]
    exact ⟨le_rfl, fun k _ T _ hT => hT.trans (mul_le_mul_of_nonneg_right hf (ht _))⟩
  have hCJ : 0 ≤ ρ.CJ := by linarith only [hρ.one_le_CJ]
  have hq' := hq.restrict Q.βd_pos.le (Ω := ΩY) (j := P.j + 1) (d := layerFactorPlus ρ.θ ρ.β (P.j + 1)) (ρ₀ := ρ.ρ₀) (ρ₁ := ρ.ρ₁) hsep.zero subset_rfl
    (key hρ.ρ₀_nonneg) (key hρ.ρ₁_nonneg) (key (t := fun i => ρ.ρ₀ i / ρ.CJ) fun i => div_nonneg (hρ.ρ₀_nonneg i) hCJ)
  have h5 := explicitConditions_step hG hComplex Q hL hM hk le_rfl (ΩX := P.Ω) (by rw [hY 0 (Nat.zero_le _)]; exact hsep.zero) hsep.zero
    (fun i hi y hy z hz => by rw [hY i hi.le]; rw [hY (i + 1) hi] at hy; exact hsep.sep i hi y hy z hz) (fun i hi => (hY i hi).symm.subset) subset_rfl hρ.half_le
    hρ.lt_one.le hρ.β_nonneg hρ.β_le hρ.ρ₀_nonneg hρ.ρ₁_nonneg hρ.growth₀ hρ.growth₁ le_rfl hρ.one_le_CJ hρ.one_le_Cα hρ.c_nonneg hρ.ρ₀_le
    (hρ.step.trans_eq (sub_zero _).symm) hρ.small hq' hA.form_mem hA.form hA.fun_mem hA.fun_sup hA.fun_holder
  simp only [zero_mul, sub_zero] at h5
  exact h5

end CoreLean.WilsonLoop

end
