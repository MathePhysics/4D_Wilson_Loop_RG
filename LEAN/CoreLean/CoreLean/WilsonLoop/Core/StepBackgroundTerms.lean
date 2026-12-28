module

public import CoreLean.StepRate
public import CoreLean.StepTorus
public import CoreLean.WilsonLoop.Core.CreatedGrid
public import CoreLean.WilsonLoop.Core.StepPolymers

@[expose] public section

/-!
# The three terms of a step at its background

Core, `thm:small-field-step`(ii), (iii), and the proof of `thm:step-density`: for a polymer in the region `Λ` of a step the sum of the new regular terms over the
points of the polymer, at the restriction of the background, is `𝖤(W) + 𝖤^d(W) + 𝖹(W)` with the values at the background quadruple. `torus_identity` contains this
for the region which is the torus.

* `FluctStep.E_eq_Em`: `𝖤(W)` at the background is the function `eq:polymer-logarithm` of the activities with the mean `0`.
* `FluctStep.sum_newE_points`: the sum of the new terms of a polymer over its points.
* `FluctStep.Zd_bg`: the terms `𝖹(W)` at the background.
* `exists_stepSum_bg`: the three terms.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep

variable {N : ℕ} [NeZero N]

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}

/-- **`𝖤(W)` at the background** is the function of the activities with the mean `0`. -/
theorem E_eq_Em (hW : W ⊆ X.ΛF) : X.E 𝒱 W = X.A.Em (X.dBg 𝒱) (fun _ => 0) X.qBg 0 W := by
  rw [WilsonLoop.Em_eq_polyE (A := X.A) (X.dBg 𝒱) (fun _ => 0) X.qBg 0 hW]
  exact polyE_congr fun Z _ _ => (X.A.actHm_zero (X.dBg 𝒱) ∅ Z X.qBg 0).symm

/-- **The sum of the new terms of a polymer over its points** is the sum of the three terms (`eq:step-family`). -/
theorem sum_newE_points {Br : ℝ} (hBr : 1 ≤ Br) (hW : W.Nonempty) (q : PairOn (N := N) 𝒢.S (X.gs W)) :
    ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ X.gs W), X.newE 𝒱 Br hBr (X.gs W) q z = X.stepSum 𝒱 Br hBr (X.gs W) q := by
  have hfin : (𝒢.S.TL (n + 1) ∩ X.gs W).Finite := (𝒢.S.finite_TL 𝒢.step.lt_k).inter_of_left _
  have hne : (𝒢.S.TL (n + 1) ∩ X.gs W).Nonempty := by
    obtain ⟨c, hc⟩ := hW
    exact ⟨_, refSite_mem_TL 𝒢.S (n + 1) c, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
  have h0 : (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 ((ncard_pos hfin).2 hne).ne')
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  show ∑ _z ∈ hfin.toFinset, (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹ * _ = _
  rw [Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, nsmul_eq_mul, ← mul_assoc, ← Complex.ofReal_natCast, mul_inv_cancel₀ h0, one_mul]

/-- **The terms `𝖹(W)` at the background** are the sums of the numbers `𝗓_c` of the average of the background over the bonds with `X_c = W`. -/
theorem Zd_bg {Br : ℝ} (hBr : 1 ≤ Br) (hW : X.gs W ⊆ 𝒢.Λ) :
    X.Zd Br hBr (X.gs W) (𝒢.bg (X.gs W)) =
      ∑ c ∈ Finset.univ.filter (fun c : Bd 𝒢.S (n + 1) => PairTerms.Xc 𝒢.S n (levelPoint 𝒢.S (n + 1) c.2) = X.gs W), JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S) :=
  Finset.sum_congr rfl fun _ hc => X.zc_bg hBr hW (Finset.mem_filter.1 hc).2

end FluctStep

/-- **The three terms of a polymer of the region at the background** (`thm:small-field-step`(iii), the proof): `𝖤(W) + 𝖤^d(W) + 𝖹(W)`, with the values at the
background quadruple. -/
theorem exists_stepSum_bg {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, (scaleGrid 𝒢.S (n + 1)).Conn W → X.gs W ⊆ 𝒢.Λ →
        X.stepSum 𝒱 Br hBr (X.gs W) (𝒢.bg (X.gs W)) = X.E 𝒱 W + X.detPolymer hBr W + X.Zd Br hBr (X.gs W) (𝒢.bg (X.gs W)) := by
  obtain ⟨c₀, hc₀, r, hr, H₂⟩ := det_terms hG hGc hconn hN R₀ hR₀
  refine ⟨c₀, hc₀, Real.log (1 + r) / 3, div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num), ?_⟩
  intro P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ Br hBr hQ a₀ a₁ hR hmm W hWc hsub
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hd : IsLocDomain 𝒢.S (n + 1) (X.gs W) := isLocDomain_gset hj hWc
  have hWF : W ⊆ X.ΛF := (gset_subset_iff hj).1 (by rw [X.gset_ΛF]; exact hsub)
  have hne : (X.gs W).Nonempty := by
    obtain ⟨c, hc⟩ := hWc.nonempty
    exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
  have hrep := (𝒱.clauses 𝒢).2.2.2.2.2.1 (n + 1) (by omega) le_rfl (X.gs W) hd (hsub.trans X.inner.sub) Br hBr a₀ a₁ hmm hR.pos₁
  have hmem : 𝒢.bg (X.gs W) ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ := ⟨_, _, hrep⟩
  obtain ⟨-, -, d₁, -⟩ := H₂ X hc hγ hBr hR _ hsub hd hne
  have h1 : X.Et 𝒱 (X.gs W) (𝒢.bg (X.gs W)) = X.E 𝒱 W := by rw [X.Et_gs 𝒱 hWF]; exact X.Ep_bg 𝒱 hWF hBr hQ hR hr hγ hrep
  have h2 : X.Ed Br hBr (X.gs W) (𝒢.bg (X.gs W)) = X.detPolymer hBr W :=
    (d₁ _ hmem).trans (X.Ed_bg hGc hconn hBr hsub hd.isCubeUnion (X.space_sub hBr hR hr hγ _ hmem))
  show X.Et 𝒱 (X.gs W) (𝒢.bg (X.gs W)) + X.Ed Br hBr (X.gs W) (𝒢.bg (X.gs W)) + X.Zd Br hBr (X.gs W) (𝒢.bg (X.gs W)) = _
  rw [h1, h2]

end WalkFamilies

end CoreLean

end
