module

public import CoreLean.DerivedMinimiserGauge
public import CoreLean.LADivRestrict
public import CoreLean.MinSums5
public import CoreLean.DT4b
public import CoreLean.LR4

@[expose] public section

/-! # The transform of a representative is a representative

BALABAN_CORE.tex, `def:pair-space`. The conditions (i)–(iv) of the space `𝔘^c_j(X; α₀, α₁, γ₀)` are invariant under the gauge transformations `u` with values
in `G`: if `(𝐔, 𝐉)` is a representative with the real part `U` and the form `A'`, then `(𝐔^u, Ad_u𝐉)` is one with `U^u` and `Ad_uA'`. In (i) the gauge of a
box is `vu⁻¹`; the norms and the Hölder quotients do not change; and in (iv) the derived configurations of the transformed pair are transforms of those of the
pair by transformations with values in `G` (`derivedMinimiser_gauge`).
* `isOfSize_gauge`, `boxGauge_gauge`, `derivedBounds_gauge`, `pairSpaceRep_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational RetainedGauge
  MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `|U^u(∂p) - 1| = |U(∂p) - 1|` for `u` with values in `G`. -/
theorem hs_plaq_gauge {n : ℕ} [NeZero n] {u : Site n → Matˣ} (hu : ∀ x, u x ∈ G.carrier) (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    hs ((plaq (U.gauge u) μ ν x : Mat) - 1) = hs ((plaq U μ ν x : Mat) - 1) := by
  have e : (((plaq (U.gauge u) μ ν x : Matˣ) : Mat) - 1) = Ad (u x) (((plaq U μ ν x : Matˣ) : Mat) - 1) := by
    rw [plaq_gauge]
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e, GaugeGroup.hs_Ad (hu x)]

omit [NeZero N] in
/-- **The size of a second entry is gauge invariant**: `Ad_u𝐉` is of the size `γ` with respect to `U^u`. -/
theorem isOfSize_gauge {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ : ℝ}
    {J : Form1 N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → Matˣ} (hu : ∀ x, u x ∈ G.carrier)
    (h : IsOfSize S hG βd X U j γ J) : IsOfSize S hG βd X (U.gauge u) j γ (AdF1 u J) := by
  obtain ⟨hγ, K, ψ, p, h⟩ := h
  have hun : ∀ z, ((u z : Matˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (hu z)
  have hsup : ∀ {ι : Type} (P : ι → Prop) (f : ι → Mat) (y : ι → Site (SequenceAverages.N0 S)),
      supOn P (fun q => ‖Ad (u (y q)) (f q)‖) = supOn P (fun q => ‖f q‖) := fun P f y =>
    congrArg sSup (Set.image_congr fun q _ => GaugeGroup.opNorm_Ad (hu _) _)
  refine ⟨hγ, AdF2 u K, AdF0 u ψ, AdF1 u p, ?_⟩
  exact {
    K_mem := fun μ ν x hμν hP => G.Ad_mem_lieC_of_mem (hu x) (h.K_mem μ ν x hμν hP)
    ψ_mem := fun x hx => G.Ad_mem_lieC_of_mem (hu x) (h.ψ_mem x hx)
    p_mem := fun μ x hI => G.Ad_mem_lieC_of_mem (hu x) (h.p_mem μ x hI)
    eq := fun μ x hI => by
      rw [Ds2_gauge, D0_gauge]
      show Ad (u x) (J μ x) = Ad (u x) (Ds2 (aC S) U K μ x) + Ad (u x) (D0 (aC S) U ψ μ x) + Ad (u x) (p μ x)
      rw [h.eq μ x hI, Ad_add, Ad_add]
    K_sup := (congrArg (sp S.L S.k j ^ 2 * ·) (hsup _ (fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => K q.1 q.2.1 q.2.2)
      fun q => q.2.2)).trans_le h.K_sup
    K_holder := (congrArg (sp S.L S.k j ^ 2 * ·) (holderNormOn_gauge_unitary S.L j U u hun βd (fun q : Fin 4 × Fin 4 => K q.1 q.2) _)).trans_le h.K_holder
    ψ_sup := (congrArg (sp S.L S.k j ^ 2 * ·) (hsup _ ψ fun q => q)).trans_le h.ψ_sup
    ψ_holder := (congrArg (sp S.L S.k j ^ 2 * ·) (holderNormOn_gauge_unitary S.L j U u hun βd (fun _ : Unit => ψ) _)).trans_le h.ψ_holder
    p_sup := (congrArg (sp S.L S.k j ^ 3 * ·) (hsup _ (fun q : Fin 4 × Site (SequenceAverages.N0 S) => p q.1 q.2) fun q => q.2)).trans_le h.p_sup
    K_skew := fun μ ν x hμν hP => by
      show Ad (u x) (K ν μ x) = -Ad (u x) (K μ ν x)
      rw [h.K_skew μ ν x hμν hP, Ad_neg] }

omit [NeZero N] in
/-- **The gauge of a box for the transformed field** is `vu⁻¹`. -/
theorem boxGauge_gauge {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {B : CoverGridBox} {K : ℝ}
    {u : Site (SequenceAverages.N0 S) → Matˣ} (hu : ∀ x, u x ∈ G.carrier) (h : BoxGauge (G := G) S U j B K) :
    BoxGauge (G := G) S (U.gauge u) j B K := by
  obtain ⟨v, A, hv, hrel, hA, hDA⟩ := h
  refine ⟨fun x => v x * (u (reduceCover (SequenceAverages.N0 S) x))⁻¹, A, fun x hx => G.carrier.mul_mem (hv x hx) (G.carrier.inv_mem (hu _)),
    fun μ x hx hx' => ?_, hA, hDA⟩
  rw [← hrel μ x hx hx']
  beta_reduce
  rw [reduceCover_add, reduceCover_unit]
  simp only [Config.gauge]
  group

/-- **The condition (iv) for the transformed pair** (see the module documentation). -/
theorem derivedBounds_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 < α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ (Ub : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → hs ((plaq Ub μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x ∈ G.lieC ∧ sp S.L S.k j * ‖H μ x‖ ≤ α₁) →
    ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ Ub (AverageHolo.moveC Ub (aC S • H)) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ (Ub.gauge u) ((AverageHolo.moveC Ub (aC S • H)).gauge u) := by
  obtain ⟨c1, hc1, hDG⟩ := derivedMinimiser_gauge G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c2, hc2, hDD⟩ := union_derived_def G hG hGc R₀ P₀ hP₀
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S Q hSL hSame hϱ hM j X α₀ α₁ hα₀ hα₁ hc₀ hc₁ Ub H hUb hPl hH u hu hD m hm1 hmj hmk Z hZX hZc
  obtain ⟨-, -, h3⟩ := hD m hm1 hmj hmk Z hZX hZc
  -- the grid of `Z`, and the units
  have hmcM := mc_lt_mM S hM
  have hmM : 1 ≤ S.mM := by omega
  have hZ' : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (m - 1))) Z := by
    rw [← gridSide_eq_mc S hmcM.le]; exact hZc
  have hj'1 : 1 ≤ S.mM - Q.mc + (m - 1) := by omega
  have hj'k : Q.mc + (S.mM - Q.mc + (m - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hmjsp : sp S.L S.k m ≤ sp S.L S.k j := S.sp_mono hmj
  have hZXf : fineSet S Z ⊆ fineSet S X := preimage_mono hZX
  have hPlZ : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x → hs ((plaq Ub μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k m) ^ 2 :=
    fun μ ν x hμν hP => (hPl μ ν x hμν (plaqIn_mono S hZXf hP)).trans (sq_ratio_mono S (l := m) hα₀ hmjsp)
  have hHZ : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → H μ x ∈ G.lieC ∧ sp S.L S.k m * ‖H μ x‖ ≤ α₁ := fun μ x hx =>
    ⟨(hH μ x ⟨hZXf hx.1, hZXf hx.2⟩).1, (mul_le_mul_of_nonneg_right hmjsp (norm_nonneg _)).trans (hH μ x ⟨hZXf hx.1, hZXf hx.2⟩).2⟩
  have hUbu : LatticeKappa.IsGField G (Ub.gauge u) := fun μ x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hUb μ x)) (G.carrier.inv_mem (hu _))
  have hPlu : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
      hs ((plaq (Ub.gauge u) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k m) ^ 2 := fun μ ν x hμν hP => by
    rw [hs_plaq_gauge hu]; exact hPlZ μ ν x hμν hP
  -- both forms: `H` for `𝐔`, and `0` for `U`
  have hmove : ∀ F : Form1 N (SequenceAverages.N0 S),
      AverageHolo.moveC (Ub.gauge u) (aC S • AdF1 u F) = (AverageHolo.moveC Ub (aC S • F)).gauge u := fun F => by
    rw [← RelativeAverage.moveC_gauge]
    exact congrArg _ (funext fun μ => funext fun x => (Ad_smul (u x) (aC S) (F μ x)).symm)
  have hzero : AverageHolo.moveC Ub (aC S • (0 : Form1 N (SequenceAverages.N0 S))) = Ub := by
    funext μ x
    simp only [AverageHolo.moveC, smul_zero, Pi.zero_apply, expU_zero, one_mul]
  have h0Z : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → (0 : Form1 N (SequenceAverages.N0 S)) μ x ∈ G.lieC ∧
      sp S.L S.k m * ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ ≤ α₁ := fun μ x _ =>
    ⟨(G.lieCSubmodule hG).zero_mem, by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hα₁.le⟩
  -- the hypotheses of the definition
  have hdef : ∀ F : Form1 N (SequenceAverages.N0 S), (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → F μ x ∈ G.lieC ∧ sp S.L S.k m * ‖F μ x‖ ≤ α₁) →
      DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (Ub.gauge u) ((AverageHolo.moveC Ub (aC S • F)).gauge u) := fun F hF => by
    rw [← hmove F]
    refine hDD S Q hSL hSame hϱ hM m hmk _ hj'1 hj'k Z hZ' (Ub.gauge u) (AdF1 u F) α₀ α₁ hα₀ hα₁ (hc₀.trans (min_le_right _ _))
      (hc₁.trans (min_le_right _ _)) hUbu hPlu fun μ x hx => ?_
    show sp S.L S.k m * ‖Ad (u x) (F μ x)‖ ≤ α₁
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact (hF μ x hx).2
  -- the bounds pass to the transform
  have hbd : ∀ F : Form1 N (SequenceAverages.N0 S), (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → F μ x ∈ G.lieC ∧ sp S.L S.k m * ‖F μ x‖ ≤ α₁) →
      (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • F)) =
          derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H)) ∨
        derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • F)) =
          derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub Ub) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ ν x →
        hs ((plaq (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (Ub.gauge u) ((AverageHolo.moveC Ub (aC S • F)).gauge u)) μ ν x : Mat) - 1) ≤
          sp S.L S.k m / sp S.L S.k j * α₀ * (a0 S / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (Ub.gauge u)
          ((AverageHolo.moveC Ub (aC S • F)).gauge u)) μ x‖ ≤ sp S.L S.k m / sp S.L S.k j * α₀) := fun F hF hor => by
    obtain ⟨b1, b2⟩ := h3 _ hor
    obtain ⟨v, hv, hE⟩ := hDG S Q hSL hSame hϱ hM m hmk _ hj'1 hj'k Z hZ' Ub hUb α₀ α₁ hα₀ hα₁ (hc₀.trans (min_le_left _ _))
      (hc₁.trans (min_le_left _ _)) hPlZ F hF u hu
    have hint := interior_of_tildeNeg_two S (n := m - 1) (by omega) hmM Z
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
    · obtain ⟨-, h6⟩ := hint μ x ⟨hP.1, hP.2.1⟩
      have hPZ : PlaqIn (fineSet S Z) μ ν x := (h6 ν hμν.symm).1
      rw [plaq_congr_in hE hPZ, hs_plaq_gauge hv]
      exact b1 μ ν x hμν hP
    · rw [SupportCont.current_local (aC S) hG _ _ μ x (six_of_interior hE (hint μ x hx)), current_gauge_of_mem_carrier (aC S) hG _ hv]
      show _ * ‖Ad (v x) _‖ ≤ _
      rw [GaugeGroup.opNorm_Ad (hv x)]
      exact b2 μ x hx
  refine ⟨hdef H hHZ, ?_, ?_⟩
  · have h := hdef 0 h0Z
    rwa [hzero] at h
  · rintro W (rfl | rfl)
    · exact hbd H hHZ (Or.inl rfl)
    · have h := hbd 0 h0Z (Or.inr (by rw [hzero]))
      rwa [hzero] at h

/-- **The transform of a representative is a representative**, with the real part `U^u` and the form `Ad_uA'` (see the module documentation). -/
theorem pairSpaceRep_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ}, j ≤ S.k → 0 ≤ α₀ → 0 < α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}, PairSpaceRep Q j X α₀ α₁ γ₀ q U A' →
    ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      PairSpaceRep Q j X α₀ α₁ γ₀ (gaugePair S u q) (supportGauge U u) (adK S u A') := by
  obtain ⟨c, hc, HD⟩ := derivedBounds_gauge G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c, hc, ?_⟩
  intro S Q hSL hSame hϱ hM j X α₀ α₁ γ₀ hj hα₀ hα₁ hc₀ hc₁ q U A' h u hu
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  -- the fields on the bonds of `X`
  have eU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → supportedConfigValue S (fineSet S X) (supportGauge U u) μ x =
      (supportedConfigValue S (fineSet S X) U).gauge u μ x := fun μ x hx => support_config_value_on S _ _ μ x hx
  have eV : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → pairConfig S (gaugePair S u q) μ x = (pairConfig S q).gauge u μ x := fun μ x hx =>
    pairConfig_gaugePair (S := S) q u (c := (μ, x)) hx
  have eA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → formValue S X (adK S u A') μ x = AdF1 u (formValue S X A') μ x := fun μ x hx => by
    rw [formValue_on S _ hx]
    show Ad (u x) (A' _) = Ad (u x) (formValue S X A' μ x)
    rw [formValue_on S _ hx]
  have eJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → formValue S X (gaugePair S u q).2 μ x = AdF1 u (formValue S X q.2) μ x := fun μ x hx =>
    formValue_on S _ hx
  have eP : ∀ {V W : Config N (SequenceAverages.N0 S)}, (∀ μ x, x ∈ bondsOf (fineSet S X) μ → V μ x = W.gauge u μ x) →
      ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → hs ((plaq V μ ν x : Mat) - 1) = hs ((plaq W μ ν x : Mat) - 1) := fun hVW μ ν x hP => by
    rw [plaq_congr_in hVW hP, hs_plaq_gauge hu]
  have hmoveX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → pairConfig S q μ x =
      AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • formValue S X A') μ x := fun μ x hx => by
    show supportedConfigValue S (fineSet S X) q.1 μ x = _
    rw [configValue_on S _ hx, h.rep]
    simp only [AverageHolo.moveC, Pi.smul_apply, configValue_on S U hx]
    rw [formValue_on S _ hx, smul_smul]
  exact {
    second_mem := fun b => by
      have e := formValue_on S (gaugePair S u q).2 b.2
      rw [← e, eJ _ _ b.2]
      show Ad (u _) (formValue S X q.2 _ _) ∈ G.lieC
      rw [formValue_on S _ b.2]
      exact G.Ad_mem_lieC_of_mem (hu _) (h.second_mem _)
    rep := fun b => by
      have e := eV _ _ b.2
      have e' : pairConfig S (gaugePair S u q) b.val.1 b.val.2 = (gaugePair S u q).1 b := configValue_on S _ b.2
      rw [← e', e]
      have e1 : pairConfig S q b.val.1 b.val.2 = q.1 b := configValue_on S _ b.2
      have e2 : supportGauge U u b = u b.val.2 * U b * (u (b.val.2 + unit _ b.val.1))⁻¹ :=
        (eU _ _ b.2 ▸ configValue_on S (supportGauge U u) b.2).symm.trans (congrArg (u b.val.2 * · * _) (configValue_on S U b.2))
      simp only [Config.gauge]
      rw [e1, e2, h.rep b]
      show _ = expU ((Complex.I * aC S) • Ad (u b.val.2) (A' b)) * _
      rw [← Ad_smul, ← expU_conj]
      group
    real_mem := fun b => by
      have e2 : supportGauge U u b = u b.val.2 * supportedConfigValue S (fineSet S X) U b.val.1 b.val.2 * (u (b.val.2 + unit _ b.val.1))⁻¹ := rfl
      rw [e2, configValue_on S U b.2]
      exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (h.real_mem b)) (G.carrier.inv_mem (hu _))
    real_plaq := fun μ ν x hμν hP => by rw [eP eU μ ν x hP]; exact h.real_plaq μ ν x hμν hP
    real_boxes := fun B hB => boxGauge_of_sub S subset_rfl (fun μ x hx hx' => eU μ _ (box_bond_mem S hB hx hx')) (fun _ h => h) (fun _ h => h)
      (boxGauge_gauge hu (h.real_boxes B hB))
    form_mem := fun b => G.Ad_mem_lieC_of_mem (hu _) (h.form_mem b)
    form_sup := by
      have e : sup1On S X (AdF1 u (formValue S X A')) = sup1On S X (formValue S X A') := by
        unfold sup1On supOn
        exact congrArg sSup (Set.image_congr fun q _ => GaugeGroup.opNorm_Ad (hu _) _)
      rw [sup1On_congr eA, e]
      exact h.form_sup
    form_grad := by
      have e : supGradOn S X ((supportedConfigValue S (fineSet S X) U).gauge u) (AdF1 u (formValue S X A')) =
          supGradOn S X (supportedConfigValue S (fineSet S X) U) (formValue S X A') := by
        unfold supGradOn supOn
        refine congrArg sSup (Set.image_congr fun q _ => ?_)
        have hg : Transports.gradU (aC S) ((supportedConfigValue S (fineSet S X) U).gauge u) (AdF1 u (formValue S X A')) (q.1, q.2.1) q.2.2 =
            Ad (u q.2.2) (Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) (formValue S X A') (q.1, q.2.1) q.2.2) := by
          show Dfw (aC S) (Config.gauge _ u) q.1 (AdF0 u (formValue S X A' q.2.1)) q.2.2 = _
          rw [Dfw_gauge]
          rfl
        rw [hg]
        exact GaugeGroup.opNorm_Ad (hu _) _
      exact (mul_le_mul_of_nonneg_left ((supGradOn_restrict S subset_rfl eU eA).trans e.le) (sq_nonneg _)).trans h.form_grad
    plaq_bound := fun μ ν x hμν hP => by rw [eP eV μ ν x hP]; exact h.plaq_bound μ ν x hμν hP
    second_size := by
      have h1 := isOfSize_restrict S hG Q.βd_pos.le (subset_refl X) le_rfl hj eU eJ (isOfSize_gauge hu h.second_size)
      rwa [div_self hsj.ne', one_pow, one_mul] at h1
    derived := by
      have hUb : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := fun μ x => by
        unfold supportedConfigValue
        split_ifs
        exacts [h.real_mem _, G.carrier.one_mem]
      have h1 := HD S Q hSL hSame hϱ hM hα₀ hα₁ hc₀ hc₁ (supportedConfigValue S (fineSet S X) U) (formValue S X A') hUb h.real_plaq
        (fun μ x hx => ⟨by rw [formValue_on S _ hx]; exact h.form_mem _,
          (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
            (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (μ, x)) hx) hsj.le).trans h.form_sup⟩) u hu
        (h.derived.anti_congr subset_rfl (fun _ _ _ => rfl) hmoveX)
      refine h1.anti_congr subset_rfl (fun μ x hx => (eU μ x hx).symm) fun μ x hx => ?_
      rw [eV μ x hx]
      simp only [Config.gauge]
      rw [hmoveX μ x hx] }

end RetainedSmallField
end CoreLean
