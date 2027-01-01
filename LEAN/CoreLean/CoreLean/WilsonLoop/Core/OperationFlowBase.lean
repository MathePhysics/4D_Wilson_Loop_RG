module

public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.OperationCouplings
public import CoreLean.WilsonLoop.Core.OperationPieceGeometry
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.SecondLinkBase
public import CoreLean.WilsonLoop.Core.SmallSystems
public import CoreLean.WilsonLoop.Core.TreatedBoxLocalFrame

/-!
# The bases of the first two links of an operation

Core, `prop:membership-operation`, `def:chain-base`, `lem:root-base`: over a family of pairs from the real pairs to an argument of an operation, the first two links have centres at the averages of the gauge field, and the base of every pair of the family is a base of their flows, with a constant which is small for small couplings.

## Main statements

* `forSmall_secondRadius`: the radii `α_{1,j}` increase, and they are at most `C_ρα_{0,j}`.
* `forSmall_linkBases`: **the centres and the bases of the first two links of an operation**.

## References

* Core `prop:membership-operation`, `prop:membership-through`, `def:chain-base`, `lem:root-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages PairConcrete Cubes Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The ratio of the radii** (Core, `def:admissible`(iv), the constants of the construction): for `q₁ = q₀` the radii `α_{1,j}` are the multiples `(C^α₁/C^α₀)α_{0,j}`, so that they increase for small couplings and are at most `C_ρα_{0,j}` for every bound `C_ρ` of the ratio. -/
theorem forSmall_secondRadius (T : ThresholdData) (hp : 0 < T.p₀) (hq : 0 ≤ T.q₀) (hpq : T.p₀ < T.q₀) (hq₁ : T.q₁ = T.q₀) :
    ForSmall T fun a C ↦ (∀ i j, i ≤ j → j ≤ C.k → a.α₁ i ≤ a.α₁ j) ∧ ∀ Cρ : ℝ, T.Cα₁ ≤ Cρ * T.Cα₀ → ∀ i ≤ C.k, a.α₁ i ≤ Cρ * a.α₀ i := by
  have hC₀ : 0 < T.Cα₀ := T.Cα₀_pos
  have hC₁ : 0 < T.Cα₁ := T.Cα₁_pos
  obtain ⟨γ₁, hγ₁, hγ₁', H⟩ := (forSmall_basic T hp hq hq₁ one_pos 0).and (forSmall_layerRadii T hq hpq one_pos)
  refine ⟨γ₁, hγ₁, hγ₁', fun γ hγ hγ' {s C} hs ↦ ?_⟩
  obtain ⟨⟨hpos, -⟩, hmono, -⟩ := H γ hγ hγ' hs
  have e (i : ℕ) (hi : i ≤ C.k) : s.α₁ i * T.Cα₀ = T.Cα₁ * s.α₀ i := by
    have e₁ : s.α₁ i = T.Cα₁ * s.ĝ i * logInv (s.ĝ i) ^ T.q₁ := hs.α₁_eq i hi
    have e₀ : s.α₀ i = T.Cα₀ * s.ĝ i * logInv (s.ĝ i) ^ T.q₀ := hs.α₀_eq i hi
    rw [e₁, e₀, hq₁]
    ring
  have h₀ (i : ℕ) (hi : i ≤ C.k) : 0 ≤ s.α₀ i := (hpos i hi).2.2.2.2.1.le
  refine ⟨fun i j hij hj ↦ le_of_mul_le_mul_right ?_ hC₀, fun Cρ hρ i hi ↦ le_of_mul_le_mul_right ?_ hC₀⟩
  · rw [e i (hij.trans hj), e j hj]
    exact mul_le_mul_of_nonneg_left (hmono i j hij hj) hC₁.le
  · calc s.α₁ i * T.Cα₀ = T.Cα₁ * s.α₀ i := e i hi
      _ ≤ Cρ * T.Cα₀ * s.α₀ i := mul_le_mul_of_nonneg_right hρ (h₀ i hi)
      _ = Cρ * s.α₀ i * T.Cα₀ := by ring

/-- **The centres and the bases of the first two links of an operation** (Core, `prop:membership-operation`, `def:chain-base`, `lem:root-base`): let the block sizes `M_c`, `M` and the size `ϱ` of the sequences of the bases be large, and let `ε` and `η/ε` be small. Then for small couplings the averages of the gauge field of an argument have centres
for the first two links at every stage, with the constant `C_RC_bρ_{1,n}` of the reference field and with gauges of the boxes in which the field is small with the constant `K_ΛMC_bρ_{1,n}`. The configuration of the base of every pair of the family is a base of both flows with the constant `τ₀ = A(C_RC_b + 1)ρ_{1,n}`, where `A` and `K_Λ` depend on `L`, `G`, and `β_d` only. The gauge field itself is a base of both flows too, with the form zero (Core, `lem:layer-base`(i)).
The constant of the reference field and `τ₀` are below any number chosen before the thresholds, and the polydiscs of the centres have the radius `C_dε`. -/
theorem forSmall_linkBases [ConnectedSpace G.carrier] (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) :
    ∃ (m₀ e₀ : ℕ) (ε₀ ϱ₀ A KΛ : ℝ), 0 < ε₀ ∧ 1 ≤ A ∧ 0 ≤ KΛ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₀ ≤ K.e → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → ∀ Cb : ℝ, 0 ≤ Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
          B.CR * (Cb * S.Φ.ρ.ρ₁ n) ≤ ϑ K ∧ A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) ≤ ϑ K ∧ ∀ D ∈ 𝒟, ∃ Zr Zr₂ : MinimiserCentre G C.toScales, (Zr.radius = B.Kd.Cd * K.nb.ε ∧ Zr₂.radius = B.Kd.Cd * K.nb.ε) ∧
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated fc) (B.CR * (Cb * S.Φ.ρ.ρ₁ n)) ∧
            S.A.h𝒳.IsSecondCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₂ S.A.centre.box Zr₂ (S.A.centre.chainOf S.ξ.treated fc) (B.CR * (Cb * S.Φ.ρ.ρ₁ n)) (KΛ * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n)) ∧
            (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∃ g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
              (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν
                (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n))
                ⟨expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig,
                  Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base), g₀⟩) ∧
              ∃ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
              (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase B.hG K.ν
                (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr₂ (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n))
                ⟨expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig,
                  Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base), g₂⟩) ∧
            -- the gauge field is a base of both flows over itself, with the form zero
            (∃ gc₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n)) ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩) ∧
              ∃ gc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr₂ (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n)) ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₂⟩ := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  have hav : B.Kₘ.a₀v ≤ baseRadius B.hr B.hG B.L := B.ha₀''.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨c₂, A₁, ϱ₁, hc₂, hA₁, H₁⟩ := B.moved.exists_firstLinkBase B.hKₘ hL hav
  obtain ⟨c₃, A₂, ϱ₂, hc₃, -, H₂⟩ := B.moved.exists_secondLinkBase B.hKₘ hL hav
  obtain ⟨e₀, B₀, hB₀, Hb⟩ := Label.AreSmallOld.exists_isBoxFrame_treatedBox_of_subset (N := N) B.hG (L := B.L) ((by norm_num : 5 ≤ 28).trans hL)
  choose! cΛ hcΛ Hb using Hb
  obtain ⟨c₁, hc₁, hc₁₂, hc₁₃⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ c₁ ≤ c₃ := ⟨min c₂ c₃, lt_min hc₂ hc₃, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨A, hAA₁, hAA₂⟩ : ∃ A : ℝ, A₁ ≤ A ∧ A₂ ≤ A := ⟨max A₁ A₂, le_max_left _ _, le_max_right _ _⟩
  have hA : 1 ≤ A := hA₁.trans hAA₁
  have hA₀ : 0 < A := one_pos.trans_le hA
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂ + 1, e₀, min c₁ A⁻¹, max ϱ₁ ϱ₂, A, B₀ ((1 + B.βd) / 2), lt_min hc₁ (inv_pos.2 hA₀), hA, hB₀ _, fun K hm he hε hη hϱ Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ ?_⟩
  -- the block size
  have hpow : B.L * (B.Kₘ.R₂ + 1) * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ + 1 ≤ B.L ^ B.Kₘ.R₂ := Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le hL)
    calc B.L * (B.Kₘ.R₂ + 1) * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ hm
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans hpow
  obtain ⟨cR, hR⟩ := B.href K.eMc hpow
  have hCR : 0 ≤ B.CR := hR.nonneg
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hηε : A * K.nb.η ≤ K.nb.ε := by
    have e₁ : K.nb.η ≤ A⁻¹ * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hε₀.le)
    calc A * K.nb.η ≤ A * (A⁻¹ * K.nb.ε) := mul_le_mul_of_nonneg_left e₁ hA₀.le
      _ = K.nb.ε := mul_inv_cancel_left₀ hA₀.ne' _
  have hηε₁ : A₁ * K.nb.η ≤ K.nb.ε := (mul_le_mul_of_nonneg_right hAA₁ K.hη.le).trans hηε
  have hηε₂ : A₂ * K.nb.η ≤ K.nb.ε := (mul_le_mul_of_nonneg_right hAA₂ K.hη.le).trans hηε
  -- the numbers
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min c₁ (min cR (cΛ K.e))) (min (min (regAvgSmallConst G B.r B.L) K.nb.ε) (min K.ν.radius (ϑ K))) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hmdef ▸ lt_min (lt_min hc₁ (lt_min hR.pos (hcΛ K.e he))) (lt_min (lt_min (regAvgSmallConst_pos G B.hr.pos hL₀) hε₀) (lt_min K.hνZ.1 (hϑ K)))
  have hmc : m ≤ c₁ := hmdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hmR : m ≤ cR := hmdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmΛ : m ≤ cΛ K.e := hmdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hma : m ≤ regAvgSmallConst G B.r B.L := hmdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmε : m ≤ K.nb.ε := hmdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmν : m ≤ K.ν.radius := hmdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmϑ : m ≤ ϑ K := hmdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLr : (1 : ℝ) ≤ (B.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL₀)
  have q₁ : 0 ≤ 2 * (B.L : ℝ) ^ 2 * Cb := by positivity
  have q₂ : 0 ≤ A * (B.CR * Cb + 1) := by positivity
  have q₃ : 0 ≤ 2 * (B.L : ℝ) ^ 2 * ϖ := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + 2 * (B.L : ℝ) ^ 2 * Cb + A * (B.CR * Cb + 1) + 2 * (B.L : ℝ) ^ 2 * ϖ := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by linarith only [hQ, q₁, q₂, q₃]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ (max 8 B.L)).and (forSmall_secondRadius T (by linarith only [h₁]) (by linarith only [h₁, h₂]) (by linarith only [h₂]) h₃)).mono fun a C hnum n S 𝒟 Yp fc p Pz Fz hArg ↦ ?_
  obtain ⟨⟨hpos, hsm, -, -, hRw⟩, hmono, -⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρ₀ (i : ℕ) : S.Φ.ρ.ρ₀ i ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min i C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ (i : ℕ) : S.Φ.ρ.ρ₁ i ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min i C.k) (min_le_right _ _)).2.2.2.2
  have hρn : 0 ≤ S.Φ.ρ.ρ₁ n := hv.ρ₁_nonneg n
  have hρi (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₁ i ≤ S.Φ.ρ.ρ₁ n := by
    rw [S.hρ]
    exact div_le_div_of_nonneg_right (hmono _ _ (min_le_min_right C.k hi) (min_le_right _ _)) hf₀.le
  -- the gauge field
  have hα₀ : 0 ≤ Cb * S.Φ.ρ.ρ₁ n := mul_nonneg hCb hρn
  have hα₂ : 2 * ((B.L : ℝ) ^ 2 * (Cb * S.Φ.ρ.ρ₁ n)) ≤ m := by
    have e₁ : 2 * (B.L : ℝ) ^ 2 * Cb * S.Φ.ρ.ρ₁ n ≤ m := hle (hρ₁ n) q₁ (by linarith only [hQ, q₂, q₃])
    linarith only [e₁]
  have hα₁ : (B.L : ℝ) ^ 2 * (Cb * S.Φ.ρ.ρ₁ n) ≤ m := by
    have e₁ : 0 ≤ (B.L : ℝ) ^ 2 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (sq_nonneg _) hα₀
    linarith only [e₁, hα₂]
  have hα : Cb * S.Φ.ρ.ρ₁ n ≤ m := (le_mul_of_one_le_left hα₀ hLr).trans hα₁
  have hτ₀ : A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) ≤ m := by
    calc A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) = A * (B.CR * Cb + 1) * S.Φ.ρ.ρ₁ n := by ring
      _ ≤ m := hle (hρ₁ n) q₂ (by linarith only [hQ, q₁, q₃])
  have ht₀ : 0 ≤ B.CR * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg hCR hα₀
  have ht : B.CR * (Cb * S.Φ.ρ.ρ₁ n) ≤ m := by
    have e₁ : B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n ≤ A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) := le_mul_of_one_le_left (add_nonneg ht₀ hρn) hA
    linarith only [e₁, hτ₀, hρn]
  have hQm : m / Q ≤ m := div_le_self hm₀.le (by linarith only [hQ, q₁, q₂, q₃])
  refine ⟨ht.trans hmϑ, hτ₀.trans hmϑ, fun D hD ↦ ?_⟩
  -- the critical fields
  have hϖ₂ : 2 * ((B.L : ℝ) ^ 2 * (ϖ * (m / Q))) ≤ m := by
    have e₁ : 2 * (B.L : ℝ) ^ 2 * ϖ * (m / Q) ≤ m := hle le_rfl q₃ (by linarith only [hQ, q₁, q₂])
    linarith only [e₁]
  have hϖ₀ : 0 ≤ ϖ * (m / Q) := mul_nonneg hϖ.le hτ.le
  have hϖ₁ : ϖ * (m / Q) ≤ m := by
    have e₁ : ϖ * (m / Q) ≤ (B.L : ℝ) ^ 2 * (ϖ * (m / Q)) := le_mul_of_one_le_left hϖ₀ hLr
    linarith only [e₁, hϖ₂, hϖ₀]
  have hαr (l : ℕ) (hl : l ≤ n) : S.Φ.αr l ≤ ϖ * (m / Q) := by
    have e₁ : S.Φ.ρ.reg l = ϖ * S.Φ.ρ.ρ₀ l := by rw [S.hρ]; rfl
    exact (S.hαr l (hl.trans hn)).trans (e₁.trans_le (mul_le_mul_of_nonneg_left (hρ₀ l) hϖ.le))
  -- the domains
  have hpst : S.A.IsPieceStage D := (hArg.stage D hD).1
  have hDY : D.Y = Yp := (hArg.stage D hD).2
  obtain ⟨hY₁, hY₂, hY₃, hY₄, hu₂, -, -⟩ := (S.isPieceGeometry ((le_max_left _ _).trans (hRw n hn))).outerStageDomains (D := D) hpst
  subst hDY
  have hY₂₀ : D.Y₂.Nonempty := by
    obtain ⟨d, hd⟩ := hArg.nonempty
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d, subset_pieceBase hd⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₂ hx₁⟩
  have hsub {Y Y' : Finset (C.pi n S.t.1.label.ord_le).Idx} (h : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites Y) ⊆ (C.pi n S.t.1.label.ord_le).unionSites Y') : Y ⊆ Y' := fun d hd ↦ by
    have hc : (C.pi n S.t.1.label.ord_le).centre d ∈ (C.pi n S.t.1.label.ord_le).unionSites Y := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
    have hc' := CubeGrid.mem_unionSites.1 (h (CubeGrid.subset_enlargeSites _ 1 _ hc))
    rwa [CubeGrid.cubeOf_centre] at hc'
  have hY₂₃ : D.Y₂ ⊆ D.Y₃ := hsub hY₃
  have hYY : D.Y₃ ⊆ D.Y := hsub hY₄
  have hY₂₄ : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y := hY₃.trans (CubeGrid.unionSites_mono hYY)
  -- the centre
  have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hcen := hArg.centre D hD
  obtain ⟨Zr, hZr, hrad, hbase⟩ := H₁ (nb := K.nb) K.hKd hε₀.le ((hε.trans (min_le_left _ _)).trans hc₁₂) K.hη.le hηε₁ ((le_max_left _ _).trans hϱ) (K.hKd ▸ K.hε.2) (eMc := K.eMc) K.hϱ hMc (cR := cR) (CR := B.CR) hR (ν := K.ν) K.hν.1 K.hν.2.1 (by rw [K.hν.2.2.2.2]; linarith only [B.hβd.1])
    (K.hKd ▸ K.hνZ.2.1) (K.hKd ▸ K.hνZ.2.2) (C := C) (n := n) (ℓ := S.t.1.label) (P := S.op n) (𝒳 := S.ξ.treated) S.A.h𝒳 S.A.hL (𝔫 := S.A.𝔫) hu (S.one_le.trans S.lt.le) (Y := D.Y₃) (Yp := D.Y) (hY₂₀.mono hY₂₃) hY₄ (R := S.A.R) (s := S.A.size) (z := S.A.centre.box)
    (Z := S.A.centre.chainOf S.ξ.treated fc) (α := Cb * S.Φ.ρ.ρ₁ n) hα₀ (hα.trans hmR) (hα₁.trans hma) (hα₂.trans hmε) (ht.trans (hmc.trans hc₁₂)) hArg.regular (hArg.axial D hD) hcen.regular₃ (K.hKd ▸ hcen.centre₃) fun X hX hXY b hb ↦ hArg.boxField X hX (hXY.trans hYY) b hb
  -- the gauges of the boxes
  have hβ₀ : 0 < (1 + B.βd) / 2 := by linarith only [B.hβd.1]
  have hβ₁ : (1 + B.βd) / 2 < 1 := by linarith only [B.hβd.2]
  have hframe : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₂ → ∃ v A, IsBoxFrame C.toScales G n ((1 + K.ν.βd) / 2) (B₀ ((1 + B.βd) / 2) * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n)) (S.t.1.label.treatedBox (S.op n).toOperationParams X) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig v A := fun X hX hXY ↦ by
    obtain ⟨v, A', h⟩ := Hb K.e he (C := C) S.hCL S.hCe (n := n) (S.hCL.le.trans ((le_max_right _ _).trans (hRw n hn))) (ℓ := S.t.1.label) (P := (S.op n).toOperationParams) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (α := Cb * S.Φ.ρ.ρ₁ n) hα₀ (hα.trans hmΛ) hArg.regular (X := X) hX
      (subset_inter (CubeGrid.unionSites_mono (hXY.trans (hY₂₃.trans hYY))) fun x hx ↦ mem_union_right _ (Label.mem_treatedRegion.2 ⟨X, hX, hx⟩))
    exact ⟨v, A', by rw [K.hν.2.2.2.2]; exact h _ hβ₀ hβ₁⟩
  obtain ⟨Zr₂, hZr₂, hrad₂, hbase₂⟩ := H₂ (nb := K.nb) K.hKd hε₀.le ((hε.trans (min_le_left _ _)).trans hc₁₃) K.hη.le hηε₂ ((le_max_right _ _).trans hϱ) (K.hKd ▸ K.hε.2) (eMc := K.eMc) K.hϱ hMc (cR := cR) (CR := B.CR) hR (ν := K.ν) K.hν.1 K.hν.2.1 (by rw [K.hν.2.2.2.2]; linarith only [B.hβd.1])
    (K.hKd ▸ K.hνZ.2.1) (K.hKd ▸ K.hνZ.2.2) (C := C) (n := n) (ℓ := S.t.1.label) (P := S.op n) (𝒳 := S.ξ.treated) S.A.h𝒳 S.A.hL (𝔫 := S.A.𝔫) hu S.one_le S.lt (Y := D.Y₂) (Yp := D.Y) ⟨hY₂₀, hu₂⟩ hY₂₄ (R := S.A.R) (s := S.A.size) (z := S.A.centre.box)
    (Z := S.A.centre.chainOf S.ξ.treated fc) (α := Cb * S.Φ.ρ.ρ₁ n) hα₀ (hα.trans hmR) (hα₁.trans hma) (hα₂.trans hmε) (ht.trans (hmc.trans hc₁₃)) hArg.regular (tΛ := B₀ ((1 + B.βd) / 2) * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n)) hframe hcen.regular₂ (K.hKd ▸ hcen.centre₂) fun X hX hXY b hb ↦ hArg.cutReference X hX (hXY.trans (hY₂₃.trans hYY)) b hb
  have main (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ((∃ g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν
            (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n))
            ⟨expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig,
              Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base), g₀⟩) ∧
          ∃ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase B.hG K.ν
            (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr₂ (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n))
            ⟨expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig,
              Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base), g₂⟩) ∧
      (∃ gc₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n)) ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩) ∧
        ∃ gc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr₂ (A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n)) ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₂⟩ := by
    obtain ⟨hPj, hPΩ, hPX, hPU⟩ := hArg.fixed (y * Complex.I)
    have hroots : S.Φ.roots = stepRoots B.hG S.Φ.D₀.toSeqDom S.Φ.αr (rootBases B.Kₘ B.hr B.hG K.nb S.Φ.ρ.Kreg S.Φ.ρ.reg S.Φ.D₀) := by
      rw [StepFrame.roots, S.hmin.isSame.rootBases_eq S.Φ.c.hr B.hr S.Φ.c.hG, S.hnb]
    have hmem := hArg.mem y hy
    rw [hroots] at hmem
    have hx₀ : 0 ≤ B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n := add_nonneg ht₀ hρn
    have hτ₁ : A₁ * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) ≤ A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_right hAA₁ hx₀
    have hτ₂ : A₂ * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) ≤ A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_right hAA₂ hx₀
    obtain ⟨⟨g₀, h₀⟩, gc₀, hc₀⟩ := hbase S.Φ.D₀ (αr := S.Φ.αr) (Kreg := S.Φ.ρ.Kreg) (reg := S.Φ.ρ.reg) (Q := S.Φ.Q₀) (ρ := S.Φ.ρ) (σ := .strict) (p := (Pz (y * Complex.I), Fz (y * Complex.I))) S.hβd.symm hmem (hPj.trans hArg.order) (fun i ↦ (congrFun hPΩ i).trans (hArg.domains i)) (hPX.trans hArg.set)
      (hPU.trans hArg.gauge) (a := ϖ * (m / Q)) (tb := S.Φ.ρ.ρ₁ n) hϖ₀ (hϖ₁.trans (hmc.trans hc₁₂)) (hϖ₂.trans hmε) hαr hρn (((hρ₁ n).trans hQm).trans (hmc.trans hc₁₂)) (fun i hi ↦ (mul_le_of_le_one_left (hv.ρ₁_nonneg i) (hv.factor_mem .strict hi).2).trans (hρi i hi)) (hτ₁.trans (hτ₀.trans hmε)) (hτ₁.trans (hτ₀.trans hmν))
    obtain ⟨⟨g₂, h₂'⟩, gc₂, hc₂'⟩ := hbase₂ S.Φ.D₀ (αr := S.Φ.αr) (Kreg := S.Φ.ρ.Kreg) (reg := S.Φ.ρ.reg) (Q := S.Φ.Q₀) (ρ := S.Φ.ρ) (σ := .strict) (p := (Pz (y * Complex.I), Fz (y * Complex.I))) S.hβd.symm hmem (hPj.trans hArg.order) (fun i ↦ (congrFun hPΩ i).trans (hArg.domains i)) (hPX.trans hArg.set)
      (hPU.trans hArg.gauge) (a := ϖ * (m / Q)) (tb := S.Φ.ρ.ρ₁ n) hϖ₀ (hϖ₁.trans (hmc.trans hc₁₃)) (hϖ₂.trans hmε) hαr hρn (((hρ₁ n).trans hQm).trans (hmc.trans hc₁₃)) (fun i hi ↦ (mul_le_of_le_one_left (hv.ρ₁_nonneg i) (hv.factor_mem .strict hi).2).trans (hρi i hi)) (hτ₂.trans (hτ₀.trans hmε)) (hτ₂.trans (hτ₀.trans hmν))
    exact ⟨⟨⟨g₀, { h₀ with isBaseRep := h₀.isBaseRep.mono hτ₁ }⟩, g₂, { h₂' with isBaseRep := h₂'.isBaseRep.mono hτ₂ }⟩, ⟨gc₀, { hc₀ with isBaseRep := hc₀.isBaseRep.mono hτ₁ }⟩, gc₂, { hc₂' with isBaseRep := hc₂'.isBaseRep.mono hτ₂ }⟩
  exact ⟨Zr, Zr₂, ⟨hrad, hrad₂⟩, hZr, hZr₂, fun y hy ↦ (main y hy).1, (main 0 ⟨by norm_num, zero_le_one⟩).2⟩

end CoreLean.WilsonLoop

end
