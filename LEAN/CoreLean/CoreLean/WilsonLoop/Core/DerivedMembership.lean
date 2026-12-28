module

public import CoreLean.WilsonLoop.Core.DerivedMoves
public import CoreLean.WilsonLoop.Core.TrivialPairMembership

@[expose] public section

/-!
# Representatives of the space on an interior domain

Core (`BALABAN_CORE.tex`), `lem:space-pairs`, `lem:minimiser-moves`, `cor:sets-second-family`. On an interior domain all sites lie in the layer of the
scale `m`, so that the conditions (E1), (E3), (E4) are bounds in the one unit `a_m`. A representative of `𝔘^c_m(X̂; α₀, α₁)` with
`α₀ ≤ r̄₀/(4C_J)` and `α₁ ≤ r̄₁/4` satisfies them with a fourth of the radii `ρ̄`, if its real part is the gauge field of the pair, and (E2) is a
condition on this gauge field alone. So a real root which is a representative of the space belongs to `𝔓_m(X̂)`, and so do the pairs which are moved over a root
at its own scale.

* `PairData.exists_forms_of_rep`: the explicit conditions.
* `IsMoveRoot`, `IsRootPair`: the bases of the moves at their own scale; `JoinedToReal.move_root`: `lem:minimiser-moves`(ii), (iii), (iv) for joined pairs.
* `exists_joined_of_real`: a real root over itself is a base of the moves and belongs to `𝔈°_m(X̂; ρ̄)`; for the trivial pair this is `lem:space-pairs`, for a
  background `lem:minimiser-moves`(i).
* `move_root_mem`: the moved pairs belong to `𝔓_m(X̂)`. The bound `eq:far-term` of the derivative there is `TermsOn.norm_deriv_move_le`, with the
  fields of `IsMoveField.line`.
-/

open Set Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- The plaquettes of a set read the configuration on its bonds only. -/
theorem plaq_congr_of_plaqIn {W : Set Fine} {U U' : Cfg} (hUU : ∀ μ x, x ∈ bondsOf W μ → U μ x = U' μ x) {μ ν : Fin 4} {x : Fine}
    (hP : PlaqIn W μ ν x) : plaq U μ ν x = plaq U' μ ν x := by
  obtain ⟨h0, hμ, hν, hμν⟩ := hP
  rw [plaq_eq, plaq_eq, hUU μ x ⟨h0, hμ⟩, hUU ν (x + unit _ μ) ⟨hμ, hμν⟩, hUU μ (x + unit _ ν) ⟨hν, by rwa [add_right_comm]⟩, hUU ν x ⟨h0, hν⟩]

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ}

/-- **The explicit conditions of a representative of the space on an interior domain** (`lem:space-pairs`, `lem:minimiser-moves`, the verification of
(E1), (E3), (E4)), with a fourth of the radii `ρ̄`, for `α₀ ≤ r̄₀/(4C_J)` and `α₁ ≤ r̄₁/4`. The form `A'` is that of the representative. -/
theorem PairData.exists_forms_of_rep (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) {P : PairData S N} (hk : P.j ≤ S.k)
    (hN : 4 * (S.L ^ P.j + 2) < SequenceAverages.N0 S) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hint : P.IsInterior)
    (hU : ∀ μ x, P.U μ x ∈ G.carrier) (hUb : ∀ μ x, P.Ub μ x ∈ G.complexified) {q : RetainedSmallField.PairOn (N := N) S P.X}
    (h1 : q.1 = restrictSupport S (fineSet S P.X) P.Ub)
    (h2 : ∀ b : XBonds S P.X, IsInteriorBond S (fineSet S P.X) b.val.1 b.val.2 → q.2 b = P.J b.val.1 b.val.2) {α₀ α₁ : ℝ} {A' : XBonds S P.X → Mat}
    (hq : PairSpaceRep Q P.j P.X α₀ α₁ α₀ q (restrictSupport S (fineSet S P.X) P.U) A') (hα₀ : α₀ ≤ r₀ / (4 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 4) :
    ∃ K ψ p, ExplicitConditions S G Q.βd P.Ω P.j P.X (fun _ => 1 / 4) (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁ (ρ.const r₀ r₁ c).CJ P.Ub P.J P.U
      (formValue S P.X A') K ψ p := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos P.j
  have hr₀ : 0 ≤ r₀ := hρ.ρ₀_nonneg 0
  have hr₁ : 0 ≤ r₁ := hρ.ρ₁_nonneg 0
  have hCJ : 1 ≤ ρ.CJ := hρ.one_le_CJ
  -- the configurations on the bonds of the domain
  have hVU : ∀ μ x, x ∈ bondsOf (fineSet S P.X) μ → supportedConfigValue S (fineSet S P.X) (restrictSupport S (fineSet S P.X) P.U) μ x = P.U μ x :=
    supportedConfigValue_restrict_apply P.X P.U
  have hVUb : ∀ μ x, x ∈ bondsOf (fineSet S P.X) μ → pairConfig S q μ x = P.Ub μ x := fun μ x hx => by
    show supportedConfigValue S (fineSet S P.X) q.1 μ x = _
    rw [h1]
    exact supportedConfigValue_restrict_apply P.X P.Ub μ x hx
  -- the second entry, with the gauge field `U`
  obtain ⟨hγ, K, ψ, p, hD⟩ : IsOfSize S hG Q.βd P.X P.U P.j α₀ (formValue S P.X q.2) := by
    have h3 := isOfSize_restrict S hG Q.βd_pos.le subset_rfl le_rfl hk (fun μ x hx => (hVU μ x hx).symm) (J' := formValue S P.X q.2)
      (fun _ _ _ => rfl) hq.second_size
    rwa [div_self hsj.ne', one_pow, one_mul] at h3
  -- the numbers
  have hd : ∀ {T t : ℝ}, 0 ≤ t → T ≤ t / 4 → T ≤ (1 / 4 : ℝ) * t := fun {T t} _ hT => by linarith only [hT]
  have hα₀J : α₀ ≤ r₀ / ρ.CJ / 4 := hα₀.trans_eq (by rw [div_div, mul_comm ρ.CJ])
  have hJ0 : 0 ≤ r₀ / ρ.CJ := div_nonneg hr₀ (by linarith only [hCJ])
  have hα₀r : α₀ ≤ r₀ / 4 := hα₀J.trans (div_le_div_of_nonneg_right (div_le_self hr₀ hCJ) (by norm_num))
  have hα₁0 : 0 ≤ α₁ := (mul_nonneg hsj.le (supOn_nonneg fun _ => norm_nonneg _)).trans hq.form_sup
  -- all sites of the domain lie in the layer of the scale of the pair
  have hsub : ∀ {i}, i ≤ P.j → P.Ω P.j ⊆ P.Ω i := fun {i} hi => by
    have h3 : ∀ t, i + t ≤ P.j → P.Ω (i + t) ⊆ P.Ω i := fun t => by
      induction t with
      | zero => exact fun _ => subset_rfl
      | succ t ih => exact fun ht => (hanti (i + t) (by omega)).trans (ih (by omega))
    have h4 := h3 (P.j - i) (by omega)
    rwa [show i + (P.j - i) = P.j by omega] at h4
  have hlay : ∀ {m : ℕ} {x : Fine}, InLayer S P.Ω P.j m x → x ∈ fineSet S P.X → m = P.j := fun {m x} hx hxX => by
    by_contra hc
    have hlt : m < P.j := lt_of_le_of_ne hx.le hc
    exact hx.notMem hlt (hsub hlt (hint _ hxX _ (by rw [dist_self]; positivity)))
  have hq0 : ∀ k : ℕ, 0 ≤ α₀ / sp S.L S.k P.j ^ k := fun k => div_nonneg hγ (pow_pos hsj k).le
  have hgrad : ∀ μ ν x, PlaqIn (fineSet S P.X) μ ν x → Transports.gradU (aC S) P.U (formValue S P.X A') (μ, ν) x =
      Transports.gradU (aC S) (supportedConfigValue S (fineSet S P.X) (restrictSupport S (fineSet S P.X) P.U)) (formValue S P.X A') (μ, ν) x :=
    fun μ ν x hP => by simp only [Transports.gradU, Dfw, hVU μ x ⟨hP.1, hP.2.1⟩]
  refine ⟨K, ψ, p, ?_⟩
  refine
    { rep := fun μ x hx => ?_
      real_mem := hU
      pair_mem := hUb
      form_mem := fun μ x hx => by rw [formValue_on S _ hx]; exact hq.form_mem _
      plaq_real := fun m x hx μ ν hne hP => ?_
      plaq_pair := fun m x hx μ ν hne hP => ?_
      form_sup := fun m x hx μ hb => ?_
      form_grad := fun m x hx μ ν hP => ?_
      K_mem := hD.K_mem
      ψ_mem := hD.ψ_mem
      p_mem := hD.p_mem
      K_skew := hD.K_skew
      second := fun μ x hI => ?_
      K_sup := fun m x hx μ ν hne hP => ?_
      K_holder := fun m x hx μ ν x' γ hne hbox hxx hd' hγ' => ?_
      ψ_sup := fun m x hx hxX => ?_
      ψ_holder := fun m x hx x' γ hbox hxx hd' hγ' => ?_
      p_sup := fun m x hx μ hI => ?_ }
  · have h3 := hq.rep ⟨(μ, x), hx⟩
    rw [h1] at h3
    rw [formValue_on S _ hx]
    exact h3
  · obtain rfl := hlay hx hP.1
    rw [← plaq_congr_of_plaqIn hVU hP]
    exact (hq.real_plaq μ ν x hne hP).trans (mul_le_mul_of_nonneg_right (hd hr₀ hα₀r) (sq_nonneg _))
  · obtain rfl := hlay hx hP.1
    rw [← plaq_congr_of_plaqIn hVUb hP]
    exact (hq.plaq_bound μ ν x hne hP).trans (mul_le_mul_of_nonneg_right (hd hr₀ hα₀r) (sq_nonneg _))
  · obtain rfl := hlay hx hb.1
    exact hd hr₁ (((le_div_iff₀' hsj).1 ((supOn_le_iff (div_nonneg hα₁0 hsj.le)).1 ((le_div_iff₀' hsj).2 hq.form_sup) (μ, x) hb)).trans hα₁)
  · obtain rfl := hlay hx hP.1
    rw [hgrad μ ν x hP]
    exact hd hr₁ (((le_div_iff₀' (pow_pos hsj 2)).1 ((supOn_le_iff (div_nonneg hα₁0 (sq_nonneg _))).1
      ((le_div_iff₀' (pow_pos hsj 2)).2 hq.form_grad) (μ, ν, x) hP)).trans hα₁)
  · rw [← h2 ⟨(μ, x), hI.1⟩ hI, ← formValue_on S q.2 hI.1]
    exact hD.eq μ x hI
  · obtain rfl := hlay hx hP.1
    exact hd hJ0 (((le_div_iff₀' (pow_pos hsj 2)).1
      ((supOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsj 2)).2 hD.K_sup) (μ, ν, x) ⟨hne, hP⟩)).trans hα₀J)
  · have h3 : x ∈ fineSet S P.X := by
      have h4 := hbox (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) (o := 0) (by simp [squareOffsets]) (fun κ => by simp) (by omega) x x')
      rwa [offSite_zero] at h4
    obtain rfl := hlay hx h3
    exact hd hJ0 (((le_div_iff₀' (pow_pos hsj 2)).1 ((holderNormOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsj 2)).2 hD.K_holder) (μ, ν) x x' γ
      ⟨hne, hbox⟩ hxx hd' hγ')).trans hα₀J)
  · obtain rfl := hlay hx hxX
    exact hd hJ0 (((le_div_iff₀' (pow_pos hsj 2)).1 ((supOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsj 2)).2 hD.ψ_sup) x hxX)).trans hα₀J)
  · have hm : S.L ^ m ≤ S.L ^ P.j := Nat.pow_le_pow_right S.Lpos hx.le
    obtain rfl := hlay hx (sites_of_box hbox (by omega)).1
    exact hd hJ0 (((le_div_iff₀' (pow_pos hsj 2)).1 ((holderNormOn_le_iff (hq0 2)).1 ((le_div_iff₀' (pow_pos hsj 2)).2 hD.ψ_holder) () x x' γ
      hbox hxx hd' hγ')).trans hα₀J)
  · obtain rfl := hlay hx hI.1.1
    exact hd hJ0 (((le_div_iff₀' (pow_pos hsj 3)).1 ((supOn_le_iff (hq0 3)).1 ((le_div_iff₀' (pow_pos hsj 3)).2 hD.p_sup) (μ, x) hI)).trans hα₀J)

/-- The size of a second entry is read at the interior bonds only. -/
theorem IsOfSize.congr_interior {βd : ℝ} {X : Set Torus} {U : Cfg} {j : ℕ} {γ : ℝ} {J J' : Forms}
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → J' μ x = J μ x) (h : IsOfSize S hG βd X U j γ J) : IsOfSize S hG βd X U j γ J' := by
  obtain ⟨hγ, K, ψ, p, hD⟩ := h
  exact ⟨hγ, K, ψ, p, { hD with eq := fun μ x hI => (hJ μ x hI).trans (hD.eq μ x hI) }⟩

variable {𝓡 𝓡₀ : Set (Root S N)} {rt : Root S N} {tw : Bool}

omit [NeZero N] in
/-- The domains of a separated sequence decrease. -/
theorem PairData.IsSeparated.anti {P : PairData S N} (h : P.IsSeparated) : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i := fun i hi y hy =>
  h.sep i hi y hy y (by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos (k := S.k) S.Lpos _).le)

/-- **The bases of the moves of `lem:minimiser-moves`** on a domain `X̂` of the scale `m`: a root of the first two forms, or a pair of the sets with the
radii `ρ`, a root of the third form. -/
inductive IsMoveRoot {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (P : PairData S N) : Prop
  | root (rt : Root S N) : rt ∈ 𝓡₀ → IsBelow rt.P P.j P.Ω P.X → P = rt.P.restrict P.j P.Ω P.X → P.IsExplicit Q (ρ.const r₀ r₁ c) .large →
      IsMoveRoot Q ρ r₀ r₁ c 𝓡 𝓡₀ P
  | third (rt : Root S N) (tw : Bool) (R : PairData S N) : Formed.InSet Q ρ 𝓡 .large rt tw P R → IsMoveRoot Q ρ r₀ r₁ c 𝓡 𝓡₀ P

/-- **The pair `p.1` with the forms `p.2` is a base of moves at its own scale `m`** on the interior domain `X`: its numbers are at most a fourth of the radii, and its
gauge field satisfies (E2) with the number `θ`. -/
structure IsRootPair (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (m : ℕ) (X : Set Torus)
    (p : PairData S N × BaseForms N S) : Prop where
  root : IsMoveRoot Q ρ r₀ r₁ c 𝓡 𝓡₀ p.1
  gauges : LayerGauges S G Q.Br p.1.Ω p.1.j p.1.X (fun _ => ρ.θ * r₀) p.1.U
  forms : ExplicitConditions S G Q.βd p.1.Ω p.1.j p.1.X (fun _ => 1 / 4) (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁
    (ρ.const r₀ r₁ c).CJ p.1.Ub p.1.J p.1.U p.2.A p.2.K p.2.ψ p.2.p
  interior : p.1.IsInterior
  separated : p.1.IsSeparated
  scale : p.1.j = m
  set : p.1.X = X

/-- **`lem:minimiser-moves`(ii), (iii), (iv) for joined pairs**: over a pair which is joined within the bases of the scale `m`, the pair moved by a field of the
scale `m` is joined within `𝔈°_m(X; ρ̄)`. -/
theorem JoinedToReal.move_root (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) {m : ℕ}
    (hk : m ≤ S.k) (hN : 4 * (S.L ^ m + 2) < SequenceAverages.N0 S) {X : Set Torus} {p : PairData S N × BaseForms N S}
    (h : JoinedToReal G {p | IsRootPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} p) {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)}
    (hA : IsMoveField Q m X p.1.U (c * r₀) A ψ') :
    JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} (p.1.move hG m p.1.Ω X A ψ', p.2.move hG p.1.Ub p.1.U A ψ') := by
  refine h.move_explicit (Q := Q) (ρ := ρ.const r₀ r₁ c) (n := m) hρ h.mem.separated.zero (fun p' hp' => ⟨_, fun _ => by norm_num, hp'.forms⟩)
    h.mem.set.symm.subset hA fun p' hp' _ e2 _ e4 B φ hB => ?_
  rw [← e4] at hB
  rw [← e2]
  obtain ⟨P, F⟩ := p'
  obtain rfl : P.j = m := hp'.scale
  obtain rfl : P.X = X := hp'.set
  have hsep : P.IsSeparated := hp'.separated
  have hint : P.IsInterior := hp'.interior
  have hf := hp'.forms.move_own hG hComplex Q hL hM hρ hk hsep hint hB
  have hE : (P.move hG P.j P.Ω P.X B φ).IsExplicit Q (ρ.const r₀ r₁ c) .strict := ⟨hp'.gauges, _, _, _, _, hf⟩
  have hb : IsBelow P P.j P.Ω P.X := ⟨le_rfl, hsep.zero, hsep.anti, fun _ _ => subset_rfl, subset_rfl⟩
  -- the moved pair is formed
  have hform : ∃ rt tw R, DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ rt tw (P.move hG P.j P.Ω P.X B φ) R := by
    cases hp'.root with
    | third rt tw R h => exact ⟨rt, false, _, .movedThird h hint hb hB⟩
    | root rt hrt hbr hPe hPE =>
      have hPe : P = rt.P.restrict P.j P.Ω P.X := hPe
      have eUb : P.Ub = rt.P.Ub := (congrArg PairData.Ub hPe).trans rfl
      have eU : P.U = rt.P.U := (congrArg PairData.U hPe).trans rfl
      have hJ0 : 0 ≤ r₀ / ρ.CJ := div_nonneg (hρ.ρ₀_nonneg 0) (zero_le_one.trans hρ.one_le_CJ)
      have hsize : IsOfSize S hG Q.βd P.X P.U P.j (r₀ / ρ.CJ) (P.move hG P.j P.Ω P.X B φ).J :=
        ExplicitConditions.isOfSize (P := P.move hG P.j P.Ω P.X B φ) (F := F.move hG P.Ub P.U B φ) hN hint hf hJ0
          (mul_le_of_le_one_left hJ0 (hρ.factor_mem .strict le_rfl).2)
      have hfree : IsFreeField Q (ρ.const r₀ r₁ c) P.j P.X rt.P.U B (P.move hG P.j P.Ω P.X B φ).J := by
        rw [← eU]
        exact ⟨hB.form_mem, hB.form.sup, hB.form.grad, hsize⟩
      have h7 := DeepFormed.free (𝓡 := 𝓡) (j := P.j) (Ω := P.Ω) (X := P.X) hrt hbr (by rw [← hPe]; exact hPE) (by rw [← hPe]; exact hint)
        (by rw [← hPe]; exact hb) hfree
      have h8 : (⟨P.j, P.Ω, P.X, MovedPlaquette.move rt.P.Ub B (a0 S), (P.move hG P.j P.Ω P.X B φ).J, rt.P.U⟩ : PairData S N) =
          P.move hG P.j P.Ω P.X B φ := by
        rw [← eUb, ← eU]
        rfl
      exact ⟨rt, false, _, h8 ▸ h7⟩
  exact ⟨hform, (PairData.IsExplicit.mono (P := P.move hG P.j P.Ω P.X B φ) hρ (.inr rfl) hsep.zero hsep.anti hE).1, hf.mono Q.βd_pos.le hsep.zero hsep.anti (fun i _ => hρ.le_large .strict P.j i) hρ.ρ₀_nonneg hρ.ρ₁_nonneg
    (by linarith only [hρ.one_le_CJ]), hint, ⟨hsep.zero, hsep.sep⟩, rfl, rfl⟩

/-- **A real root over itself** (`lem:space-pairs`, `lem:minimiser-moves`(i)): the restriction of a root of the first two forms, which is a gauge field with a real second
entry, to an interior domain of the scale `m`, on which it is a representative of `𝔘^c_m(X; α₀, α₁)`, is a base of the moves and belongs to `𝔈°_m(X; ρ̄)`. -/
theorem exists_joined_of_real (hComplex : G.carrier ≤ G.complexified) (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) {m : ℕ} (hk : m ≤ S.k)
    (hN : 4 * (S.L ^ m + 2) < SequenceAverages.N0 S) (hrt : rt ∈ 𝓡₀)
    {Ω : ℕ → Set Torus} {X : Set Torus} (hb : IsBelow rt.P m Ω X) (hint : (rt.P.restrict m Ω X).IsInterior) (hsep : (rt.P.restrict m Ω X).IsSeparated)
    (hU : ∀ μ x, rt.P.U μ x ∈ G.carrier) (hUb : rt.P.Ub = rt.P.U) (hJ : ∀ μ x, rt.P.J μ x ∈ G.lie)
    (hE2 : LayerGauges S G Q.Br Ω m X (fun _ => ρ.θ * r₀) rt.P.U) {α₀ α₁ : ℝ} {A' : XBonds S X → Mat}
    (hrep : PairSpaceRep Q m X α₀ α₁ α₀ (restrictPair S X rt.P.Ub rt.P.J) (restrictSupport S (fineSet S X) rt.P.U) A')
    (hα₀ : α₀ ≤ r₀ / (4 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 4) :
    ∃ F, JoinedToReal G {p | IsRootPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} (rt.P.restrict m Ω X, F) ∧
      JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} (rt.P.restrict m Ω X, F) := by
  have hr₁ : 0 ≤ r₁ := hρ.ρ₁_nonneg 0
  obtain ⟨K, ψ, p, h1⟩ := (rt.P.restrict m Ω X).exists_forms_of_rep hρ hk hN hb.anti hint hU (fun μ x => by
    show rt.P.Ub μ x ∈ G.complexified
    rw [hUb]; exact hComplex (hU μ x)) rfl (fun _ _ => rfl) hrep hα₀ hα₁
  have h2 := h1.of_gauge hComplex (fun _ _ => mul_nonneg (by norm_num) hr₁) (J' := rt.P.J) fun _ _ _ => rfl
  have h3 := ExplicitConditions.hermitian hG (F := ⟨0, K, ψ, p⟩) h2 hJ
  have h4 : ExplicitConditions S G Q.βd Ω m X (fun _ => 1 / 4) (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁ (ρ.const r₀ r₁ c).CJ rt.P.Ub rt.P.J rt.P.U 0
      (fun μ ν y => matLine (K μ ν y) 0) (fun y => matLine (ψ y) 0) (fun μ y => matLine (p μ y) 0) := by rw [hUb]; exact h3
  have hf : ∀ i, 1 / 4 ≤ (ρ.const r₀ r₁ c).factor .large m i := fun i => by
    refine le_trans ?_ (hρ.le_large .strict m i)
    have h5 : 1 - ρ.β ≤ layerFactor ρ.β m i := by
      have h6 : ρ.β * (1 - (2⁻¹ : ℝ) ^ (m - i)) ≤ ρ.β := mul_le_of_le_one_right hρ.β_nonneg (sub_le_self _ (by positivity))
      show 1 - ρ.β ≤ 1 - ρ.β * (1 - (2⁻¹ : ℝ) ^ (m - i))
      linarith only [h6]
    have h7 : ρ.β ≤ 1 / 4 := hρ.β_le
    have h8 := mul_le_mul (show 1 / 2 ≤ ρ.θ from hρ.half_le) (show 3 / 4 ≤ layerFactor ρ.β m i by linarith only [h5, h7]) (by norm_num)
      (by linarith only [show 1 / 2 ≤ ρ.θ from hρ.half_le])
    show 1 / 4 ≤ ρ.θ * layerFactor ρ.β m i
    linarith only [h8]
  have h5 := h4.mono Q.βd_pos.le hb.zero hb.anti (fun i _ => hf i) hρ.ρ₀_nonneg hρ.ρ₁_nonneg (by linarith only [hρ.one_le_CJ])
  have hg : LayerGauges S G Q.Br Ω m X (fun i => (ρ.const r₀ r₁ c).gaugeFactor .large * (ρ.const r₀ r₁ c).ρ₀ i) rt.P.U := by
    have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
    have ha := a0_pos S
    have hE' : ∀ (B : CoverBox) (i : ℕ), B.side * a0 S / sp S.L S.k i * Q.Br * (ρ.θ * r₀) ≤
        B.side * a0 S / sp S.L S.k i * Q.Br * ((ρ.const r₀ r₁ c).gaugeFactor .large * (ρ.const r₀ r₁ c).ρ₀ i) := fun B i => by
      have := Lattices.sp_pos (k := S.k) S.Lpos i
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show ρ.θ ≤ 1 from hρ.lt_one.le) (hρ.ρ₀_nonneg i)) (by positivity)
    exact ⟨fun i hi B hB => (hE2.box_class i hi B hB).mono_const (hE' B i), fun B hB hB' => (hE2.box_top B hB hB').mono_const (hE' B m)⟩
  have hE : (rt.P.restrict m Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .large :=
    ⟨hg, _, _, _, _, h5⟩
  have hreal : (rt.P.restrict m Ω X).IsReal G := fun μ x => ⟨by show rt.P.Ub μ x ∈ G.carrier; rw [hUb]; exact hU μ x, hJ μ x⟩
  have hz : ∀ {M : Mat}, M ∈ G.lieC → matLine M 0 ∈ G.lie := fun hM => by
    have h6 := matLine_real hG hM 0
    rwa [Complex.ofReal_zero] at h6
  have hF : FormsReal G X (⟨0, fun μ ν y => matLine (K μ ν y) 0, fun y => matLine (ψ y) 0, fun μ y => matLine (p μ y) 0⟩ : BaseForms N S) :=
    ⟨fun _ _ _ => G.zero_mem_lie, fun μ ν x hne hx => hz (h1.K_mem μ ν x hne hx), fun x hx => hz (h1.ψ_mem x hx), fun μ x hx => hz (h1.p_mem μ x hx)⟩
  exact ⟨⟨0, fun μ ν y => matLine (K μ ν y) 0, fun y => matLine (ψ y) 0, fun μ y => matLine (p μ y) 0⟩,
    .of_real ⟨.root rt hrt hb rfl hE, hE2, h4, hint, hsep, rfl, rfl⟩ hreal hF,
    .of_real ⟨⟨rt, false, _, .root hrt hb⟩, hE.1, h5, hint, hsep, rfl, rfl⟩ hreal hF⟩

/-- **`lem:minimiser-moves`(ii), (iii), (iv)**: let `P = (𝐔, 𝐉)` be a pair which is joined within the bases of the moves on the interior domain `X̂` of the scale `m`,
and which is a representative of `𝔘^c_m(X̂; α₀/2, α₁/2)`. Let the numbers `eq:shift-domain` of `𝐀` and `ψ'` be at most
`min{r̄₂, α₂}`, `α₂ = c₁₅ min{α₀, α₁}`. Then the moved pair is a pair of `𝔓_m(X̂)`. -/
theorem move_root_mem (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 28 ≤ S.L → 1 ≤ S.mM →
    ∀ {ρ : StepRadii} {r₀ r₁ c : ℝ}, (ρ.const r₀ r₁ c).IsValid N S.L → ∀ {𝓡 𝓡₀ : Set (Root S N)} {P : PairData S N} {F : BaseForms N S} {m : ℕ}
      {X : Set (Tor (ellT S.L S.mT))}, JoinedToReal G {p | IsRootPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} (P, F) → m ≤ S.k → 4 * (S.L ^ m + 2) < SequenceAverages.N0 S →
    ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → ∀ {A' : XBonds S X → Mat},
      PairSpaceRep Q m X (α₀ / 2) (α₁ / 2) (α₀ / 2) (restrictPair S X P.Ub P.J) (restrictSupport S (fineSet S X) P.U) A' →
    ∀ {A : Form1 N (SequenceAverages.N0 S)} {ψ' : Form0 N (SequenceAverages.N0 S)},
      IsMoveField Q m X P.U (min (c * r₀) (c₁₅ * min α₀ α₁)) A ψ' →
        (movedPair S hG (restrictPair S X P.Ub P.J) A ψ', restrictSupport S (fineSet S X) P.U) ∈ derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hSS⟩ := space_stability_ii G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hMc hL hM ρ r₀ r₁ c hρ 𝓡 𝓡₀ P F m X hP hk hN α₀ α₁ hα₀ hα₁ hα₀a hα₁a A' hrep A ψ' hA
  have hA2 := hA.congr_config hN (U' := supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) P.U)) fun μ x hx =>
    (supportedConfigValue_restrict_apply X P.U μ x hx).symm
  have h4 := (hSS S Q hSL hSame hϱ hMc hk hα₀ hα₁ hα₀a hα₁a hrep _ hA2.form_mem _ hA2.fun_mem (min_le_right _ _) hA2.form.sup
    hA2.form.grad hA2.form.holder hA2.fun_sup hA2.fun_holder).1
  have hh := min_le_left (c * r₀) (c₁₅ * min α₀ α₁)
  obtain ⟨h5, h6⟩ := movedPair_eq_move hG P (q := restrictPair S X P.Ub P.J) rfl (fun _ _ => rfl) m P.Ω A ψ'
  exact ⟨_, _, hP.move_root hComplex hL hM hρ hk hN
    ⟨hA.form_mem, hA.fun_mem, ⟨hA.form.sup.trans hh, hA.form.grad.trans hh, hA.form.holder.trans hh⟩, hA.fun_sup.trans hh, hA.fun_holder.trans hh⟩, h5, h6, rfl, _, h4⟩

end CoreLean.WilsonLoop

end
