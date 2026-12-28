module

public import CoreLean.LAVIb
public import CoreLean.RegMem7
public import CoreLean.LP4a
public import CoreLean.LR5
public import CoreLean.RegularOn
public import CoreLean.AA3c

@[expose] public section

/-! # `prop:localised-action`(vi), the constituents of the first kind are representatives of pairs

BALABAN_CORE.tex, proof of `prop:localised-action`(vi): for a term at scale `j` on `X ⊂ Ω_j` (`X ⊂ Λ_j`), with the
points within `R₁M₁a_j` of `X` in `Y^∼`, the restriction to `X` of the pair `(e^{iA'}U, 𝐉)` is a representative of a
pair of `𝔘^c_j(X; α₀, α₁)` with the deviation `A'|_X` and the real part `U|_X`, by `lem:regular-membership` at scale
`j`. Its hypotheses are read off (a)–(c) of (vi):
* (a): `U` takes values in `G`, and the bounds `eq:base-field-bounds` with `t` on the sites of `Y^∼` restrict to the
  points within `R₁M₁a_j` of `X` (`retainedBaseFieldBounds_subset`);
* (b): the form and its gradient at scale `j` on `X`, from the bound at each site of `Y^♯` with the unit `a(x) ⩾ a_j`
  (`cube_form_sup`, `cube_form_grad`, the component at most the norm of the vector);
* (c): `𝐉` is of the size `γ₀` at scale `j` on `X` (`isOfSize_of_localSize`).
* `layer_term_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constituents of the first kind of (vi) are representatives of pairs** (see the module documentation). -/
theorem layer_term_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      27 ≤ S.R → Q.mc ≤ S.mM → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
      m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 512 →
    ∀ (Ysh Yt Zq : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
      (A' J : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
      (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)),
      -- (a)
      (∀ μ x, U μ x ∈ G.carrier) → RetainedBaseFieldBounds (S := S) hG (fineSet S Yt) U t →
      -- (b)
      (∀ μ x, A' μ x ∈ G.lieC) →
      WalkFamilies.FormBoundOn S (fineSet S Ysh) U A' n' →
      -- (c)
      (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ μ ν x, K ν μ x = -K μ ν x) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      (∀ μ x, IsInteriorBond S (fineSet S Ysh) μ x →
        J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x) →
      LocalSizeAt Yt U Q.βd γ₀ K ψ p →
      -- the pair on `Zq`
    ∀ (q : PairOn (N := N) S Zq) (Ux : SupportedConfig S (fineSet S Zq) N) (Ax : XBonds S Zq → Mat),
      (∀ b, Ux b = U b.val.1 b.val.2) → (∀ b, Ax b = A' b.val.1 b.val.2) → (∀ b, q.2 b = J b.val.1 b.val.2) →
      (∀ b, q.2 b ∈ G.lieC) → (∀ b, q.1 b = expU ((Complex.I * aC S) • Ax b) * Ux b) →
      -- the term
    ∀ {j : ℕ}, j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))), X ⊆ S.Ω j → X ⊆ Zq → X ⊆ Ysh →
      extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) ⊆ Yt →
    ∀ α₀ α₁ γ₀' : ℝ, Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' →
      PairSpaceRep Q j X α₀ α₁ γ₀' (restrictPairTo S Zq X q) (restrictRealTo S Zq X Ux)
        (restrictFormTo S Zq X Ax) := by
  classical
  obtain ⟨c₅, cdl, Crm, _Cdl, hc₅, hcdl, hCrm, -, hRM⟩ :=
    regular_membership G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, hc₅, hcdl, hCrm, ?_⟩
  intro S Q hSL hSame hϱ h27 hmc hM hm₁ hRMS t n' γ₀ ht hn' hγ₀ h20 hsm hsN hn5 Ysh Yt Zq U A' J K ψ p hUG hB
    hA'l hb hKm hKs hψm hpm heq hloc q Ux Ax hUx hAx hqJ hql hrep j hjk X hXj hXZ hXY hXe α₀ α₁ γ₀' hα₀ hα₁ hγ
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hXYt : X ⊆ Yt := (subset_extSet S X (by positivity)).trans hXe
  have hXl : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω j := fun x hx => hXj hx
  have hfXY : fineSet S X ⊆ fineSet S Ysh := preimage_mono hXY
  have hfXZ : fineSet S X ⊆ fineSet S Zq := preimage_mono hXZ
  -- the restrictions read `U`, `A'`, `J` on the bonds of `X`
  have hUX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      supportedConfigValue S (fineSet S X) (restrictRealTo S Zq X Ux) μ x = U μ x := fun μ x hx => by
    rw [configValue_on S _ hx]
    show supportedConfigValue S (fineSet S Zq) Ux μ x = U μ x
    rw [configValue_on S Ux (show (μ, x) ∈ supportBondSet S (fineSet S Zq) from ⟨hfXZ hx.1, hfXZ hx.2⟩)]
    exact hUx _
  have hUX' : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      supportedConfigValue S (fineSet S X) (restrictRealTo S Zq X Ux) μ x =
        supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U) μ x := fun μ x hx => by
    rw [hUX μ x hx, configValue_on S _ hx]
    rfl
  have hAX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      formValue S X (restrictFormTo S Zq X Ax) μ x = formValue S X (restrictForm S X A') μ x := fun μ x hx => by
    rw [formValue_on S _ hx, formValue_on S _ hx]
    show formValue S Zq Ax μ x = A' μ x
    rw [formValue_on S Ax (show (μ, x) ∈ supportBondSet S (fineSet S Zq) from ⟨hfXZ hx.1, hfXZ hx.2⟩)]
    exact hAx _
  have hJX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → formValue S X (restrictPairTo S Zq X q).2 μ x = J μ x :=
    fun μ x hx => by
      rw [formValue_on S _ hx]
      show formValue S Zq q.2 μ x = J μ x
      rw [formValue_on S q.2 (show (μ, x) ∈ supportBondSet S (fineSet S Zq) from ⟨hfXZ hx.1, hfXZ hx.2⟩)]
      exact hqJ _
  -- (a)
  have hBe : RetainedBaseFieldBounds (S := S) hG
      (fineSet S (extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j))) U t :=
    retainedBaseFieldBounds_subset (preimage_mono hXe) hB
  have hUe : ∀ b : XBonds S X, restrictRealTo S Zq X Ux b = U b.val.1 b.val.2 := fun b => by
    have h := hUX b.val.1 b.val.2 b.prop
    rwa [configValue_on S _ b.prop] at h
  -- (b)
  have hAl : ∀ b, restrictFormTo S Zq X Ax b ∈ G.lieC := fun b => by
    show formValue S Zq Ax b.val.1 b.val.2 ∈ G.lieC
    rw [formValue_on S Ax (bond_mem_of_subset S hXZ b), hAx]
    exact hA'l _ _
  have hbs : ∀ x ∈ fineSet S Ysh, ∀ μ, vectorBlockSpacing S x * ‖A' μ x‖ ≤ n' := fun x hx μ =>
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => A' μ x) μ) (vectorBlockSpacing_pos S x).le).trans (hb x hx).1
  have hbg : ∀ x ∈ fineSet S Ysh, ∀ μ ν, PlaqIn (fineSet S X) ν μ x → vectorBlockSpacing S x ^ 2 *
      ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U ν x) (A' μ (x + unit _ ν)) - A' μ x)‖ ≤ n' := fun x hx μ ν hP =>
    (le_add_of_nonneg_left (mul_nonneg (vectorBlockSpacing_pos S x).le (norm_nonneg _))).trans
      ((hb x hx).2 ν μ ⟨hfXY hP.1, hfXY hP.2.1, hfXY hP.2.2.1, hfXY hP.2.2.2⟩)
  have hsup : sp S.L S.k j * sup1On S X (formValue S X (restrictFormTo S Zq X Ax)) ≤ n' :=
    (mul_le_mul_of_nonneg_left (sup1On_restrict S subset_rfl hAX) hspj.le).trans
      (cube_form_sup S X hfXY hXl A' hn'.le hbs)
  have hgrad : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) (restrictRealTo S Zq X Ux))
      (formValue S X (restrictFormTo S Zq X Ax)) ≤ n' :=
    (mul_le_mul_of_nonneg_left (supGradOn_restrict S subset_rfl hUX' hAX) (by positivity)).trans
      (cube_form_grad S X hfXY hXl U A' hn'.le hbg)
  -- (c)
  have hql' : ∀ b, (restrictPairTo S Zq X q).2 b ∈ G.lieC := fun b => by
    show formValue S Zq q.2 b.val.1 b.val.2 ∈ G.lieC
    rw [formValue_on S q.2 (bond_mem_of_subset S hXZ b)]
    exact hql _
  have hsize : IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) (restrictRealTo S Zq X Ux)) j γ₀
      (formValue S X (restrictPairTo S Zq X q).2) :=
    isOfSize_of_localSize S hG Q.βd_pos.le hXY hXYt hjk hXl hUX hJX hKm hKs hψm hpm heq hγ₀ hloc
  -- the representation
  have hrep' : ∀ b, (restrictPairTo S Zq X q).1 b =
      expU ((Complex.I * aC S) • restrictFormTo S Zq X Ax b) * restrictRealTo S Zq X Ux b := fun b => by
    show supportedConfigValue S (fineSet S Zq) q.1 b.val.1 b.val.2 =
      expU ((Complex.I * aC S) • formValue S Zq Ax b.val.1 b.val.2) *
        supportedConfigValue S (fineSet S Zq) Ux b.val.1 b.val.2
    rw [configValue_on S q.1 (bond_mem_of_subset S hXZ b), formValue_on S Ax (bond_mem_of_subset S hXZ b),
      configValue_on S Ux (bond_mem_of_subset S hXZ b)]
    exact hrep _
  exact (hRM S Q hSL hSame hϱ h27 hmc hM hm₁ hRMS hjk X hXj ht hn' h20 hsm hsN hn5 (restrictPairTo S Zq X q)
    (restrictRealTo S Zq X Ux) (restrictFormTo S Zq X Ax) U (fun μ x _ _ => hUG μ x) hBe hUe hAl hsup hgrad hql'
    hsize hrep').2 α₀ α₁ γ₀' hα₀ hα₁ hγ

end RetainedSmallField
end CoreLean

end
