module

public import CoreLean.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.JoinedReal

@[expose] public section

/-!
# The conjugate of a representative is a representative

Core (`BALABAN_CORE.tex`), `def:pair-space`. For a pair `(𝐔, 𝐉)` with `𝐔 = e^{ia₀A'}U` let the conjugate pair be `((𝐔^*)⁻¹, 𝐉^*)`; it has the same real part `U` and the form `A'^*`.
The conditions (i)–(iv) of the space `𝔘^c_j(X; α₀, α₁, γ₀)` hold for it with the same constants: the plaquette of the conjugate configuration is the adjoint of the plaquette of the
opposite orientation, the norms do not change, and in (iv) the derived configuration of the conjugate pair is the conjugate of that of the pair. For the last point write
`A' = X + iY` with `X`, `Y` in `𝔤`; the derived configuration of `e^{ia₀(X + τY)}U` is holomorphic in `τ` and has values in `G` for real `τ`, so that its values at `i` and `-i` are conjugate.
So the real part of a function on the space is a function on the space.

* `plaq_conjC`, `current_conjC`, `isOfSize_conj`: the lattice quantities.
* `derivedMinimiser_conj`, `derivedBounds_conj`, `pairSpaceRep_conj`.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational RetainedGauge
  MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal WalkFamilies RetainedSmallField ConjAlgebra

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Differences, plaquettes, and currents -/

section Lattice

variable {n : ℕ} [NeZero n]

/-- The conjugate of a unit is the adjoint of its inverse. -/
theorem coe_conjU_eq (W : GLN) : ((conjU W : GLN) : Mat) = ((W⁻¹ : GLN) : Mat)ᴴ := by
  rw [conjU, ← star_inv]
  rfl

/-- The plaquette of the conjugate configuration is the conjugate of the plaquette. -/
theorem plaq_conjC (U : Config N n) (μ ν : Fin 4) (x : Site n) : plaq (conjC U) μ ν x = conjU (plaq U μ ν x) := hol_conjC U _

/-- **The plaquettes of the conjugate configuration** are as near to `1` as those of the opposite orientation. -/
theorem hs_plaq_conjC (U : Config N n) (μ ν : Fin 4) (x : Site n) : hs ((plaq (conjC U) μ ν x : Mat) - 1) = hs ((plaq U ν μ x : Mat) - 1) := by
  have e : ((plaq (conjC U) μ ν x : GLN) : Mat) - 1 = (((plaq U ν μ x : GLN) : Mat) - 1)ᴴ := by
    rw [plaq_conjC, coe_conjU_eq, plaq_swap U μ ν x, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [e, hs_conjTranspose]

theorem Dfw_conjC {a : ℂ} (ha : star a = a) (U : Config N n) (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dfw a (conjC U) μ (fun x => (l x)ᴴ) x = (Dfw a U μ l x)ᴴ := by
  show a⁻¹ • (Ad (conjU (U μ x)) (l (x + unit n μ))ᴴ - (l x)ᴴ) = (a⁻¹ • (Ad (U μ x) (l (x + unit n μ)) - l x))ᴴ
  rw [Ad_conjU, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, star_inv₀, ha]

theorem Dbw_conjC {a : ℂ} (ha : star a = a) (U : Config N n) (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dbw a (conjC U) μ (fun x => (l x)ᴴ) x = (Dbw a U μ l x)ᴴ := by
  show a⁻¹ • (Ad ((conjC U).val ⟨x, μ, false⟩) (l (x - unit n μ))ᴴ - (l x)ᴴ) = (a⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (l (x - unit n μ)) - l x))ᴴ
  rw [val_conjC, Ad_conjU, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, star_inv₀, ha]

theorem Ds2_conjC {a : ℂ} (ha : star a = a) (U : Config N n) (K : Form2 N n) (μ : Fin 4) (x : Site n) :
    Ds2 a (conjC U) (fun μ ν x => (K μ ν x)ᴴ) μ x = (Ds2 a U K μ x)ᴴ := by
  unfold Ds2
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · exact Dbw_conjC ha U ν (K ν μ) x
  · exact Matrix.conjTranspose_zero.symm

theorem imW_conjU (W : GLN) : imW (conjU W) = (imW W)ᴴ := by
  have e : ((conjU W)⁻¹ : GLN) = star W := inv_inv _
  have h : (((conjU W)⁻¹ : GLN) : Mat) = (W : Mat)ᴴ := by rw [e]; rfl
  unfold imW
  rw [h, coe_conjU_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub]
  have h2 : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    rw [star_div₀, star_one, star_mul', Complex.star_def, Complex.conj_I, map_ofNat]
    rw [mul_neg, div_neg]
  rw [h2, neg_smul, ← smul_neg, neg_sub]

/-- **The current of the conjugate configuration** is the adjoint of the current. -/
theorem current_conjC [NeZero N] {G : GaugeGroup N} {a : ℂ} (ha : star a = a) (hG : G.LieInput) (U : Config N n) (μ : Fin 4) (x : Site n) :
    current a hG (conjC U) μ x = (current a hG U μ x)ᴴ := by
  have e : curv a hG (conjC U) = fun μ ν x => (curv a hG U μ ν x)ᴴ := by
    funext μ ν x
    show (a ^ 2)⁻¹ • piProj hG (imW (plaq (conjC U) μ ν x)) = ((a ^ 2)⁻¹ • piProj hG (imW (plaq U μ ν x)))ᴴ
    rw [plaq_conjC, imW_conjU, proj_conjTranspose, Matrix.conjTranspose_smul, star_inv₀, star_pow, ha]
  unfold current
  rw [e]
  exact Ds2_conjC ha U _ μ x

/-- A gauge field is its own conjugate. -/
theorem conjC_of_isGField {G : GaugeGroup N} {U : Config N n} (hU : LatticeKappa.IsGField G U) : conjC U = U :=
  funext fun μ => funext fun x => conjU_of_unitary (G.unitary _ (hU μ x))

theorem holderNormOn_conj {ι : Type*} (L j : ℕ) {U : Config N n} (hU : conjC U = U) (β : ℝ) (f : ι → Site n → Mat) (P : ι → Site n → Site n → Prop) :
    holderNormOn L j U β (fun i x => (f i x)ᴴ) P = holderNormOn L j U β f P := by
  have key : ∀ (i : ι) (x x' : Site n) (γ : List (Bond n)), ‖Ad (U.hol γ) (f i x')ᴴ - (f i x)ᴴ‖ = ‖Ad (U.hol γ) (f i x') - f i x‖ := fun i x x' γ => by
    have h1 : U.hol γ = conjU (U.hol γ) := by
      conv_lhs => rw [← hU]
      exact hol_conjC U γ
    have h2 : Ad (U.hol γ) (f i x')ᴴ = (Ad (U.hol γ) (f i x'))ᴴ := by
      conv_lhs => rw [h1]
      exact Ad_conjU _ _
    rw [h2, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  unfold holderNormOn holderTermsOn
  simp only [key]

end Lattice

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

theorem star_aC : star (aC S) = aC S := Complex.conj_ofReal _

/-- **The size of a second entry does not change under the conjugation.** -/
theorem isOfSize_conj {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} (hU : conjC U = U) {j : ℕ} {γ : ℝ}
    {J : Form1 N (SequenceAverages.N0 S)} (h : IsOfSize S hG βd X U j γ J) : IsOfSize S hG βd X U j γ fun μ x => (J μ x)ᴴ := by
  obtain ⟨hγ, K, ψ, p, h⟩ := h
  have hsup : ∀ {ι : Type} (P : ι → Prop) (f : ι → Mat), supOn P (fun q => ‖(f q)ᴴ‖) = supOn P (fun q => ‖f q‖) := fun P f =>
    congrArg sSup (Set.image_congr fun q _ => Matrix.l2_opNorm_conjTranspose _)
  refine ⟨hγ, fun μ ν x => (K μ ν x)ᴴ, fun x => (ψ x)ᴴ, fun μ x => (p μ x)ᴴ, ?_⟩
  exact {
    K_mem := fun μ ν x hμν hP => GaugeGroup.conjTranspose_mem_lieC (h.K_mem μ ν x hμν hP)
    ψ_mem := fun x hx => GaugeGroup.conjTranspose_mem_lieC (h.ψ_mem x hx)
    p_mem := fun μ x hI => GaugeGroup.conjTranspose_mem_lieC (h.p_mem μ x hI)
    eq := fun μ x hI => by
      have e1 := Ds2_conjC (star_aC (S := S)) U K μ x
      have e2 := Dfw_conjC (star_aC (S := S)) U μ ψ x
      rw [hU] at e1 e2
      show (J μ x)ᴴ = Ds2 (aC S) U (fun μ ν x => (K μ ν x)ᴴ) μ x + Dfw (aC S) U μ (fun x => (ψ x)ᴴ) x + (p μ x)ᴴ
      rw [e1, e2, h.eq μ x hI, Matrix.conjTranspose_add, Matrix.conjTranspose_add]
      rfl
    K_sup := (congrArg (sp S.L S.k j ^ 2 * ·) (hsup _ fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => K q.1 q.2.1 q.2.2)).trans_le h.K_sup
    K_holder := (congrArg (sp S.L S.k j ^ 2 * ·) (holderNormOn_conj S.L j hU βd (fun q : Fin 4 × Fin 4 => K q.1 q.2) _)).trans_le h.K_holder
    ψ_sup := (congrArg (sp S.L S.k j ^ 2 * ·) (hsup _ ψ)).trans_le h.ψ_sup
    ψ_holder := (congrArg (sp S.L S.k j ^ 2 * ·) (holderNormOn_conj S.L j hU βd (fun _ : Unit => ψ) _)).trans_le h.ψ_holder
    p_sup := (congrArg (sp S.L S.k j ^ 3 * ·) (hsup _ fun q : Fin 4 × Site (SequenceAverages.N0 S) => p q.1 q.2)).trans_le h.p_sup
    K_skew := fun μ ν x hμν hP => by
      show (K ν μ x)ᴴ = -(K μ ν x)ᴴ
      rw [h.K_skew μ ν x hμν hP, Matrix.conjTranspose_neg] }

/-! ### The derived configuration -/

omit [NeZero N] in
/-- The hermitian parts of an element of `𝔤^c` are in `𝔤`. -/
theorem reIm_mem_lie (hG : G.LieInput) {A : Mat} (hA : A ∈ G.lieC) : (1 / 2 : ℂ) • (A + Aᴴ) ∈ G.lie ∧ (-(Complex.I / 2)) • (A - Aᴴ) ∈ G.lie := by
  have hA' := GaugeGroup.conjTranspose_mem_lieC hA
  refine ⟨GaugeGroup.mem_lie_iff.2 ⟨(G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem hA hA'), ?_⟩,
    GaugeGroup.mem_lie_iff.2 ⟨(G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem hA hA'), ?_⟩⟩
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    congr 1
    norm_num
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, ← neg_sub A Aᴴ, smul_neg, ← neg_smul]
    congr 1
    rw [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
    ring

/-- **The derived configuration of the conjugate pair** (see the module documentation). -/
theorem derivedMinimiser_conj (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ) (hl : l ≤ S.k) (j' : ℕ), 1 ≤ j' → Q.mc + j' ≤ S.mT + S.k → ∀ (Z : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z →
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ H : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → H μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H μ x‖ ≤ c₁) →
      ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • fun μ x => (H μ x)ᴴ)) μ x =
          conjU (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H)) μ x) := by
  obtain ⟨c1, K, hc1, hK, hDC⟩ := union_disc_chart G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c2, K₂, hc2, -, hDF⟩ := union_dev_facts G hG hGc R₀ P₀ hP₀
  refine ⟨min c1 c2 / 3, div_pos (lt_min hc1 hc2) (by norm_num), ?_⟩
  intro S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPl H hH μ x hx
  have hm0 : 0 < min c1 c2 := lt_min hc1 hc2
  have hsl := Lattices.sp_pos (k := S.k) S.Lpos l
  have k0 : (S.L : ℝ) ^ 2 * c₀ ≤ min c1 c2 := hc₀c.trans (by linarith only [hm0])
  have k1 : (S.L : ℝ) * (3 * c₁) ≤ min c1 c2 := by linarith only [hc₁c]
  -- the family of forms
  let F : ℂ → Form1 N (SequenceAverages.N0 S) := fun τ => (fun μ x => (1 / 2 : ℂ) • (H μ x + (H μ x)ᴴ)) + τ • fun μ x => (-(Complex.I / 2)) • (H μ x - (H μ x)ᴴ)
  have hF : ∀ τ μ x, F τ μ x = (1 / 2 : ℂ) • (H μ x + (H μ x)ᴴ) + τ • ((-(Complex.I / 2)) • (H μ x - (H μ x)ᴴ)) := fun _ _ _ => rfl
  have hFa : ∀ τ : ℂ, ‖τ‖ < 2 → AnalyticAt ℂ F τ := fun τ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hFb : ∀ τ : ℂ, ‖τ‖ < 2 → ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → F τ μ x ∈ G.lieC ∧ sp S.L S.k l * ‖F τ μ x‖ ≤ 3 * c₁ := fun τ hτ μ x hx => by
    obtain ⟨h1, h2⟩ := hH μ x hx
    obtain ⟨a1, a2⟩ := reIm_mem_lie hG h1
    refine ⟨(G.lieCSubmodule hG).add_mem (GaugeGroup.lie_subset_lieC a1) ((G.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC a2)), ?_⟩
    have b0 : ‖(H μ x)ᴴ‖ = ‖H μ x‖ := Matrix.l2_opNorm_conjTranspose _
    have b1 : ‖(1 / 2 : ℂ) • (H μ x + (H μ x)ᴴ)‖ ≤ ‖H μ x‖ := by
      rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have := norm_add_le (H μ x) (H μ x)ᴴ
      linarith only [this, b0]
    have b2 : ‖(-(Complex.I / 2)) • (H μ x - (H μ x)ᴴ)‖ ≤ ‖H μ x‖ := by
      rw [norm_smul, show ‖(-(Complex.I / 2) : ℂ)‖ = 1 / 2 by rw [norm_neg, norm_div, Complex.norm_I]; norm_num]
      have := norm_sub_le (H μ x) (H μ x)ᴴ
      linarith only [this, b0]
    have b3 : ‖F τ μ x‖ ≤ 3 * ‖H μ x‖ := by
      rw [hF]
      refine ((norm_add_le _ _).trans (add_le_add b1 ((norm_smul_le τ _).trans (mul_le_mul hτ.le b2 (norm_nonneg _) (by norm_num))))).trans (le_of_eq ?_)
      ring
    have := mul_le_mul_of_nonneg_left b3 hsl.le
    linarith only [this, h2]
  have hFr : ∀ (r : ℝ) μ x, x ∈ bondsOf (fineSet S Z) μ → (F r μ x)ᴴ = F r μ x := fun r μ x hx => by
    obtain ⟨a1, a2⟩ := reIm_mem_lie hG (hH μ x hx).1
    rw [hF, Matrix.conjTranspose_add, Matrix.conjTranspose_smul (r : ℂ), (GaugeGroup.mem_lie_iff.1 a1).2, (GaugeGroup.mem_lie_iff.1 a2).2, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨d, hd, hdτ⟩ := hDC S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ (3 * c₁) hc₀ (by linarith only [hc₁]) (k0.trans (min_le_left _ _))
    (k1.trans (min_le_left _ _)) hPl 2 two_pos F hFa hFb
  set dev : ℂ → LBond (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) → Mat := fun τ =>
    supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (AverageHolo.moveC Ub (aC S • F τ))) with hdev
  -- the values at the real parameters
  have hreal : ∀ r : ℝ, ‖(r : ℂ)‖ < 2 → d.moved (dev r) μ x ∈ G.carrier := fun r hr => by
    obtain ⟨hBn, hBl, -, -⟩ := hdτ r hr
    have hBr : ∀ c, dev r c ∈ G.lie := by
      have h1 := (hDF S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ (3 * c₁) hc₀ (by linarith only [hc₁]) (k0.trans (min_le_right _ _))
        (k1.trans (min_le_right _ _)) hPl (fun b => F r b.val.1 b.val.2) (fun b => (hFb r hr b.val.1 b.val.2 b.property).1)
        (fun b => (hFb r hr b.val.1 b.val.2 b.property).2)).2.2.2.2.2 fun b =>
          GaugeGroup.mem_lie_iff.2 ⟨(hFb r hr b.val.1 b.val.2 b.property).1, hFr r b.val.1 b.val.2 b.property⟩
      have e : supportMove (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub) (fun b => F r b.val.1 b.val.2) =
          restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) (AverageHolo.moveC Ub (aC S • F r)) := by
        funext b
        show expU ((Complex.I * aC (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)) • F r b.val.1 b.val.2) * Ub b.val.1 b.val.2 =
          expU (Complex.I • (aC S • F r b.val.1 b.val.2)) * Ub b.val.1 b.val.2
        rw [smul_smul]
        rfl
      rw [e] at h1
      exact h1
    have hsmall : ‖dev r‖ < Q.P.C_d * d.ε₁ := by
      have hLc₁ : 0 < (S.L : ℝ) * (3 * c₁) := mul_pos (by exact_mod_cast S.Lpos) (by linarith only [hc₁])
      have hKL : 0 ≤ K * ((S.L : ℝ) * (3 * c₁)) := mul_nonneg hK hLc₁.le
      have h2L : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) := by positivity
      have hBε : K * ((S.L : ℝ) * (3 * c₁)) < d.ε₁ := by rw [hd]; linarith only [hLc₁, hKL, h2L]
      exact (hBn.trans_lt hBε).trans_le (le_mul_of_one_le_left (hKL.trans hBε.le) Q.P.one_le_C_d)
    obtain ⟨-, -, hAll⟩ := d.move
    obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hAll (dev r) hsmall hBl
    obtain ⟨-, -, -, hmin⟩ := hR hBr
    exact hmin.2.1.1 ⟨(μ, x), hx⟩
  -- the two ends of the segment
  have hI : ∀ y ∈ Icc (-1 : ℝ) 1, ‖(y : ℂ) * Complex.I‖ < 2 := fun y hy => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 hy).trans_lt one_lt_two
  have hs : ∀ y : ℝ, star ((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := fun y => by
    rw [star_mul', show star (y : ℂ) = (y : ℂ) from Complex.conj_ofReal y, show star Complex.I = -Complex.I from Complex.conj_I]
    push_cast; ring
  have hn : ∀ y ∈ Icc (-1 : ℝ) 1, -y ∈ Icc (-1 : ℝ) 1 := fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hf : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun τ => (d.moved (dev τ) μ x : Mat)) (y * Complex.I) := fun y hy => (hdτ _ (hI y hy)).2.2.1 μ x
  have hf' : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun τ => star (d.moved (dev (star τ)) μ x : Mat)) (y * Complex.I) := fun y hy => by
    have h5 := analyticAt_star_star (f := fun τ => (d.moved (dev τ) μ x : Mat)) (hf _ (hn y hy))
    rwa [hs, neg_neg] at h5
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have key := eq_on_segment (f := fun τ => star (d.moved (dev (star τ)) μ x : Mat) * (d.moved (dev τ) μ x : Mat)) (g := fun _ => 1)
    (fun y hy => (hf' y hy).mul (hf y hy)) (fun _ _ => analyticAt_const) (by
      have h1 : ∀ᶠ r : ℝ in 𝓝 0, ‖(r : ℂ)‖ < 2 := (Complex.continuous_ofReal.norm.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds two_pos)
      filter_upwards [h1] with r hr
      rw [show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]
      exact Matrix.mem_unitaryGroup_iff'.1 (G.unitary _ (hreal r hr))) hm
  have eI : star (((-1 : ℝ) : ℂ) * Complex.I) = Complex.I := by rw [hs]; push_cast; ring
  have e1 : F Complex.I = H := by
    funext μ x
    rw [hF, smul_smul, show Complex.I * -(Complex.I / 2) = 1 / 2 by rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; norm_num]
    module
  have e2 : F (((-1 : ℝ) : ℂ) * Complex.I) = fun μ x => (H μ x)ᴴ := by
    funext μ x
    rw [hF, smul_smul, show ((-1 : ℝ) : ℂ) * Complex.I * -(Complex.I / 2) = -(1 / 2) by
      push_cast
      rw [show (-1 : ℂ) * Complex.I * -(Complex.I / 2) = Complex.I * Complex.I / 2 by ring, Complex.I_mul_I]; norm_num]
    module
  have h1 := (hdτ Complex.I (by rw [Complex.norm_I]; exact one_lt_two)).2.2.2 μ x hx
  have h2 := (hdτ _ (hI _ hm)).2.2.2 μ x hx
  rw [e1] at h1
  rw [e2] at h2
  have e1' : dev Complex.I = supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (AverageHolo.moveC Ub (aC S • H))) := by rw [hdev]; beta_reduce; rw [e1]
  have e2' : dev (((-1 : ℝ) : ℂ) * Complex.I) = supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
      (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (AverageHolo.moveC Ub (aC S • fun μ x => (H μ x)ᴴ))) := by rw [hdev]; beta_reduce; rw [e2]
  rw [h1, h2, ← e1', ← e2']
  have h3 : star (d.moved (dev Complex.I) μ x) * d.moved (dev (((-1 : ℝ) : ℂ) * Complex.I)) μ x = 1 := Units.ext (by
    have h4 : star (d.moved (dev (star (((-1 : ℝ) : ℂ) * Complex.I))) μ x : Mat) * (d.moved (dev (((-1 : ℝ) : ℂ) * Complex.I)) μ x : Mat) = 1 := key
    rw [eI] at h4
    exact h4)
  exact (inv_eq_of_mul_eq_one_right h3).symm

/-- **The bounds of the derived configurations pass to the conjugate pair.** -/
theorem derivedBounds_conj (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 < α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ (Ub : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → hs ((plaq Ub μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x ∈ G.lieC ∧ sp S.L S.k j * ‖H μ x‖ ≤ α₁) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ Ub (AverageHolo.moveC Ub (aC S • H)) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ Ub (AverageHolo.moveC Ub (aC S • fun μ x => (H μ x)ᴴ)) := by
  obtain ⟨c1, hc1, hDG⟩ := derivedMinimiser_conj G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c2, hc2, hDD⟩ := union_derived_def G hG hGc R₀ P₀ hP₀
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S Q hSL hSame hϱ hM j X α₀ α₁ hα₀ hα₁ hc₀ hc₁ Ub H hUb hPl hH hD m hm1 hmj hmk Z hZX hZc
  obtain ⟨-, h2, h3⟩ := hD m hm1 hmj hmk Z hZX hZc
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
  refine ⟨hDD S Q hSL hSame hϱ hM m hmk _ hj'1 hj'k Z hZ' Ub (fun μ x => (H μ x)ᴴ) α₀ α₁ hα₀ hα₁ (hc₀.trans (min_le_right _ _))
      (hc₁.trans (min_le_right _ _)) hUb hPlZ fun μ x hx =>
        (congrArg (sp S.L S.k m * ·) (Matrix.l2_opNorm_conjTranspose (H μ x))).trans_le (hHZ μ x hx).2, h2, ?_⟩
  rintro W (rfl | rfl)
  · obtain ⟨b1, b2⟩ := h3 _ (Or.inl rfl)
    have hE := hDG S Q hSL hSame hϱ hM m hmk _ hj'1 hj'k Z hZ' Ub hUb α₀ α₁ hα₀ hα₁ (hc₀.trans (min_le_left _ _)) (hc₁.trans (min_le_left _ _)) hPlZ H hHZ
    have hint := interior_of_tildeNeg_two S (n := m - 1) (by omega) hmM Z
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
    · obtain ⟨-, h6⟩ := hint μ x ⟨hP.1, hP.2.1⟩
      have hPZ : PlaqIn (fineSet S Z) μ ν x := (h6 ν hμν.symm).1
      have e := plaq_congr_in (W := conjC (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H)))) hE hPZ
      rw [e, hs_plaq_conjC]
      exact b1 ν μ x hμν.symm (plaqIn_swap hP)
    · have e := SupportCont.current_local (aC S) hG _ (conjC (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H)))) μ x
        (six_of_interior hE (hint μ x hx))
      rw [e, current_conjC (star_aC (S := S)) hG, Matrix.l2_opNorm_conjTranspose]
      exact b2 μ x hx
  · exact h3 _ (Or.inr rfl)

/-- **The conjugate of a representative is a representative**, with the same real part and the form `A'^*` (see the module documentation). -/
theorem pairSpaceRep_conj (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ}, 0 ≤ α₀ → 0 < α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ {q : RetainedSmallField.PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}, PairSpaceRep Q j X α₀ α₁ γ₀ q U A' →
      PairSpaceRep Q j X α₀ α₁ γ₀ (fun b => conjU (q.1 b), fun b => (q.2 b)ᴴ) U fun b => (A' b)ᴴ := by
  obtain ⟨c, hc, HD⟩ := derivedBounds_conj G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c, hc, ?_⟩
  intro S Q hSL hSame hϱ hM j X α₀ α₁ γ₀ hα₀ hα₁ hc₀ hc₁ q U A' h
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hUb : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    exacts [h.real_mem _, G.carrier.one_mem]
  have hUc := conjC_of_isGField hUb
  -- the fields of the conjugate pair
  have eF : ∀ B : XBonds S X → Mat, formValue S X (fun b => (B b)ᴴ) = fun μ x => (formValue S X B μ x)ᴴ := fun B => by
    funext μ x
    unfold formValue
    split_ifs
    exacts [rfl, Matrix.conjTranspose_zero.symm]
  have eV : pairConfig S (fun b => conjU (q.1 b), fun b => (q.2 b)ᴴ) = conjC (pairConfig S q) := by
    funext μ x
    show supportedConfigValue S (fineSet S X) (fun b => conjU (q.1 b)) μ x = conjU (supportedConfigValue S (fineSet S X) q.1 μ x)
    unfold supportedConfigValue
    split_ifs
    exacts [rfl, conjU_one.symm]
  have hmoveX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → pairConfig S q μ x =
      AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • formValue S X A') μ x := fun μ x hx => by
    show supportedConfigValue S (fineSet S X) q.1 μ x = _
    rw [configValue_on S _ hx, h.rep]
    simp only [AverageHolo.moveC, Pi.smul_apply, configValue_on S U hx]
    rw [formValue_on S _ hx, smul_smul]
  have hrep : ∀ b, conjU (q.1 b) = expU ((Complex.I * aC S) • (A' b)ᴴ) * U b := fun b => by
    have h1 : aC S • (A' b)ᴴ = (aC S • A' b)ᴴ := by rw [Matrix.conjTranspose_smul, star_aC]
    rw [h.rep b, conjU_mul, mul_smul, conjU_expU, mul_smul, h1, conjU_of_unitary (G.unitary _ (h.real_mem b))]
  exact {
    second_mem := fun b => GaugeGroup.conjTranspose_mem_lieC (h.second_mem b)
    rep := hrep
    real_mem := h.real_mem
    real_plaq := h.real_plaq
    real_boxes := h.real_boxes
    form_mem := fun b => GaugeGroup.conjTranspose_mem_lieC (h.form_mem b)
    form_sup := by
      have e : sup1On S X (fun μ x => (formValue S X A' μ x)ᴴ) = sup1On S X (formValue S X A') := by
        unfold sup1On RetainedSmallField.supOn
        exact congrArg sSup (Set.image_congr fun q _ => Matrix.l2_opNorm_conjTranspose _)
      rw [eF, e]
      exact h.form_sup
    form_grad := by
      have e : supGradOn S X (supportedConfigValue S (fineSet S X) U) (fun μ x => (formValue S X A' μ x)ᴴ) =
          supGradOn S X (supportedConfigValue S (fineSet S X) U) (formValue S X A') := by
        unfold supGradOn RetainedSmallField.supOn
        refine congrArg sSup (Set.image_congr fun q _ => ?_)
        have hg : Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) (fun μ x => (formValue S X A' μ x)ᴴ) (q.1, q.2.1) q.2.2 =
            (Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) (formValue S X A') (q.1, q.2.1) q.2.2)ᴴ := by
          have h1 := Dfw_conjC (star_aC (S := S)) (supportedConfigValue S (fineSet S X) U) q.1 (formValue S X A' q.2.1) q.2.2
          rw [hUc] at h1
          exact h1
        rw [hg]
        exact Matrix.l2_opNorm_conjTranspose _
      rw [eF, e]
      exact h.form_grad
    plaq_bound := fun μ ν x hμν hP => by
      rw [eV, hs_plaq_conjC]
      exact h.plaq_bound ν μ x hμν.symm (plaqIn_swap hP)
    second_size := by
      rw [eF]
      exact isOfSize_conj hUc h.second_size
    derived := by
      have h1 := HD S Q hSL hSame hϱ hM hα₀ hα₁ hc₀ hc₁ (supportedConfigValue S (fineSet S X) U) (formValue S X A') hUb h.real_plaq
        (fun μ x hx => ⟨by rw [formValue_on S _ hx]; exact h.form_mem _,
          (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
            (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (μ, x)) hx) hsj.le).trans h.form_sup⟩)
        (h.derived.anti_congr subset_rfl (fun _ _ _ => rfl) hmoveX)
      refine h1.anti_congr subset_rfl (fun _ _ _ => rfl) fun μ x hx => ?_
      have h2 := hrep ⟨(μ, x), hx⟩
      show expU (Complex.I • (aC S • (formValue S X A' μ x)ᴴ)) * supportedConfigValue S (fineSet S X) U μ x =
        supportedConfigValue S (fineSet S X) (fun b => conjU (q.1 b)) μ x
      rw [configValue_on S U hx, configValue_on S (fun b => conjU (q.1 b)) hx, formValue_on S _ hx, smul_smul]
      exact h2.symm }

end WilsonLoop

end CoreLean

end
