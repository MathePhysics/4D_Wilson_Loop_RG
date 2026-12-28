module

public import CoreLean.SS6a
public import CoreLean.SS6o

@[expose] public section

/-! # `prop:space-stability`(ii), SS6p: the statement

`prop:space-stability`(ii): there are numbers `a₆ > 0` and `c₁₅ > 0`, depending on `L` and `G` only (through the
constants `P₀` of the minimal sequences and the numbers of `union_disc_bound`, `union_derived_def`), such that for all
`α₀, α₁ ∈ [0, a₆]`, if `(𝐔, 𝐉)` is a representative of `𝔘^c_j(X; ½α₀, ½α₁)` with real part `U` and form `A'`, and `𝐀`,
`ψ'` satisfy `eq:shift-domain` with `ρ ≤ c₁₅ min{α₀, α₁}`, then the moved pair belongs to `𝔘^c_j(X; α₀, α₁)`, with the
real part `U` and the form `𝔷' = a₀⁻¹Ψ(a₀𝐀, a₀A')`. The conditions (i)–(iii) are `moved_conditions` (SS6a); the condition
(iv) is `moved_order_bound` (SS6o) for `ρ > 0` at the moved configuration, the condition (iv) of the pair itself (with
`½α₀ ≤ α₀`) for `U_{m,Z}(U; U)`, and, for `ρ = 0`, the moved configuration agrees with `𝐔` on the bonds of `X`
(`𝐀 = 0` there), so that the condition (iv) of the pair is that of the moved pair (`DerivedBounds.anti_congr`).
The number `a₆` is the least of thirteen bounds, each of the form `b/(k + 1)` for a condition `kα ≤ b`
(`small_of_le_div`), and `c₁₅ = 1/D` with `D = 8 + 2(13 + 3072N) + 64(1 + 2560N)(B₃L² + C_mmKL)`.
* `small_of_le_div`, `space_stability_ii`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  MovedPlaquette

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A condition `kα ≤ b` from `α ≤ a ≤ b/(k + 1)`. -/
theorem small_of_le_div {k b α a : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α) (hαa : α ≤ a) (ha : a ≤ b / (k + 1)) : k * α ≤ b := by
  have hk1 : 0 < k + 1 := by linarith only [hk]
  have h1 : (k + 1) * α ≤ b := by
    have := mul_le_mul_of_nonneg_left (hαa.trans ha) hk1.le
    rwa [mul_div_cancel₀ _ hk1.ne'] at this
  linarith only [h1, hα]

/-- **`prop:space-stability`(ii)** (see the module documentation). -/
theorem space_stability_ii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
    ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) →
    ∀ (ψ' : Form0 N (SequenceAverages.N0 S)), (∀ y, ψ' y ∈ G.lieC) → ∀ {ρ : ℝ}, ρ ≤ c₁₅ * min α₀ α₁ →
      sp S.L S.k j * sup1On S X A ≤ ρ →
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ →
      sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A ≤ ρ →
      sp S.L S.k j ^ 2 * sup0On S X ψ' ≤ ρ →
      sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ' ≤ ρ →
      PairSpaceRep Q j X α₀ α₁ α₀ (movedPair S hG q A ψ') U (movedRepForm S A' A) ∧
        movedPair S hG q A ψ' ∈ pairSpace₂ Q j X α₀ α₁ := by
  obtain ⟨c, K, r, C, cD, hc, hK, hr, hC, hcD, hMOB⟩ := moved_order_bound G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨-, -, -, -, haV1, hB₃1, -⟩ := hP₀
  -- the numbers
  have hN1 : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := by linarith only [hN1]
  have hL0 : (0 : ℝ) ≤ R₀.L := by positivity
  have hB₃0 : 0 ≤ P₀.B₃ := by linarith only [hB₃1]
  have hCmm0 : 0 ≤ P₀.Cmm := P₀.B₆_nonneg.trans P₀.B₆_le
  have hE0 : 0 ≤ P₀.Cmm * (K * (R₀.L : ℝ)) := mul_nonneg hCmm0 (mul_nonneg hK hL0)
  set D : ℝ := 8 + 2 * (13 + 3 * (1024 * (N : ℝ))) + 64 * (1 + 2560 * (N : ℝ)) *
    (P₀.B₃ * (R₀.L : ℝ) ^ 2 + P₀.Cmm * (K * (R₀.L : ℝ))) with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  set m48 : ℝ := min (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N)) with hm48
  have hm48p : 0 < m48 := lt_min (by positivity) (by positivity)
  set a₆ : ℝ :=
    min (min c cD / ((R₀.L : ℝ) ^ 2 / 2 + 1))
    (min (P₀.aV1 / ((R₀.L : ℝ) ^ 2 + 1))
    (min ((1 / 512) / (Real.sqrt N * (P₀.B₃ * (R₀.L : ℝ) ^ 2) + 1))
    (min ((1 / (48 * Real.sqrt N)) / (P₀.B₃ * (R₀.L : ℝ) ^ 2 + 1))
    (min ((2 * r) / ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * (R₀.L : ℝ) ^ 2) + 1))
    (min m48
    (min (min c cD / ((R₀.L : ℝ) + 1))
    (min ((1 / 512) / (P₀.Cmm * (K * (R₀.L : ℝ)) + 1))
    (min ((1 / (48 * Real.sqrt N)) / (P₀.Cmm * (K * (R₀.L : ℝ)) + 1))
    (min ((r / 2) / ((R₀.L : ℝ) * (P₀.Cmm * (K * (R₀.L : ℝ))) + 1))
    (min ((1 / 8) / (C * ((R₀.L : ℝ) * (P₀.Cmm * (K * (R₀.L : ℝ)))) + 1))
    (min (1 / (128 + 1)) (1 / 32)))))))))))) with ha₆
  have hcc : 0 < min c cD := lt_min hc hcD
  have ha₆p : 0 < a₆ := by
    rw [ha₆]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min hm48p (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by norm_num))))))))))))
  have k1 : a₆ ≤ min c cD / ((R₀.L : ℝ) ^ 2 / 2 + 1) :=
    min_le_left _ _
  have k2 : a₆ ≤ P₀.aV1 / ((R₀.L : ℝ) ^ 2 + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have k3 : a₆ ≤ (1 / 512) / (Real.sqrt N * (P₀.B₃ * (R₀.L : ℝ) ^ 2) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : a₆ ≤ (1 / (48 * Real.sqrt N)) / (P₀.B₃ * (R₀.L : ℝ) ^ 2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k5 : a₆ ≤ (2 * r) / ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * (R₀.L : ℝ) ^ 2) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have k6 : a₆ ≤ m48 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have k7 : a₆ ≤ min c cD / ((R₀.L : ℝ) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have k8 : a₆ ≤ (1 / 512) / (P₀.Cmm * (K * (R₀.L : ℝ)) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have k9 : a₆ ≤ (1 / (48 * Real.sqrt N)) / (P₀.Cmm * (K * (R₀.L : ℝ)) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have k10 : a₆ ≤ (r / 2) / ((R₀.L : ℝ) * (P₀.Cmm * (K * (R₀.L : ℝ))) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))
  have k11 : a₆ ≤ (1 / 8) / (C * ((R₀.L : ℝ) * (P₀.Cmm * (K * (R₀.L : ℝ)))) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))))
  have k12 : a₆ ≤ 1 / (128 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))))
  have k13 : a₆ ≤ 1 / 32 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))))))
  refine ⟨a₆, 1 / D, ha₆p, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk X α₀ α₁ hα₀ hα₁ hα₀a hα₁a q U A' hq A hAl ψ' hψl ρ hρc hA1 hA2 hA3 hψ1 hψ2
  have eL : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have eaV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have eB₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have eCmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hρ0 : 0 ≤ ρ := (mul_nonneg hsj.le (supOn_nonneg fun _ => norm_nonneg _)).trans hA1
  -- `Dρ ≤ α₀` and `Dρ ≤ α₁`
  have hDρ : D * ρ ≤ min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_left hρc hDpos.le
    rwa [← mul_assoc, mul_one_div_cancel hDpos.ne', one_mul] at this
  have hDρ₀ : D * ρ ≤ α₀ := hDρ.trans (min_le_left _ _)
  have hDρ₁ : D * ρ ≤ α₁ := hDρ.trans (min_le_right _ _)
  obtain ⟨-, -, h8ρ, h13ρ⟩ := stability_arith (n := (N : ℝ)) (B := P₀.B₃ * (R₀.L : ℝ) ^ 2)
    (E := P₀.Cmm * (K * (R₀.L : ℝ))) (by positivity) (by positivity) hE0 hα₀ hα₁ hρ0 hD hDρ₀ hDρ₁
  have hρa : ρ ≤ a₆ := by linarith only [h8ρ, hα₁a, hρ0]
  -- the conditions (i)–(iii)
  have hcond := moved_conditions S hG hComplex hjk hq.conditions hα₀
    (by have := add_le_add hα₀a hα₁a; linarith only [this, k6, hm48]) A hAl ψ' hψl (hρa.trans k6)
    (by linarith only [h8ρ, hρ0]) h13ρ hA1 hA2 hA3 hψ1 hψ2
  -- the condition (iv)
  have hD' : DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ (supportedConfigValue S (fineSet S X) U)
      (pairConfig S (movedPair S hG q A ψ')) := by
    have hq4 := hq.derived.mono (show α₀ / 2 ≤ α₀ by linarith only [hα₀])
    rcases hρ0.eq_or_lt with hρz | hρp
    · -- `ρ = 0`: the move does not change the configuration on `X`
      refine DerivedBounds.anti_congr subset_rfl (fun _ _ _ => rfl) (fun μ x hx => ?_) hq4
      have hA0 : A μ x = 0 := by
        have h1 := le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
          (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx
        have h2 := (mul_le_mul_of_nonneg_left h1 hsj.le).trans hA1
        rw [← hρz] at h2
        have h3 : ‖A μ x‖ ≤ 0 := by
          by_contra h4
          push_neg at h4
          have := mul_pos hsj h4
          linarith only [this, h2]
        exact norm_le_zero_iff.1 h3
      show supportedConfigValue S (fineSet S X) q.1 μ x =
        supportedConfigValue S (fineSet S X) (movedPair S hG q A ψ').1 μ x
      rw [configValue_on S _ hx, configValue_on S _ hx]
      show q.1 _ = move (pairConfig S q) A (a0 S) μ x
      simp only [move, hA0, smul_zero, expU_zero, one_mul]
      exact (configValue_on S q.1 hx).symm
    · intro m hm1 hmj hmk Z hZX hZc
      obtain ⟨-, hHU, hW⟩ := hq4 m hm1 hmj hmk Z hZX hZc
      have hsmall := fun (h : (S.L : ℝ) ^ 2 * (α₀ / 2) ≤ min c cD) => h
      obtain ⟨hHm, hPm, hJm⟩ := hMOB S Q hSL hSame hϱ hM hq A hAl ψ' hcond.rep hcond.form_mem hα₀ hρp
        hA1
        (by rw [eB₃, eCmm, eL]; exact hDρ₀) (by rw [eB₃, eCmm, eL]; exact hDρ₁)
        (by linarith only [hα₁a, k12]) (by linarith only [hρa, k13])
        (by
          rw [eL, show (R₀.L : ℝ) ^ 2 * (α₀ / 2) = ((R₀.L : ℝ) ^ 2 / 2) * α₀ by ring]
          exact small_of_le_div (by positivity) hα₀ hα₀a k1)
        (by rw [eL]; exact small_of_le_div hL0 hα₁ hα₁a k7)
        (by
          rw [eL, eaV1, show 2 * ((R₀.L : ℝ) ^ 2 * (α₀ / 2)) = (R₀.L : ℝ) ^ 2 * α₀ by ring]
          exact small_of_le_div (by positivity) hα₀ hα₀a k2)
        (by
          rw [eL, eB₃, show Real.sqrt N * (P₀.B₃ * (2 * ((R₀.L : ℝ) ^ 2 * (α₀ / 2)))) =
            (Real.sqrt N * (P₀.B₃ * (R₀.L : ℝ) ^ 2)) * α₀ by ring]
          exact small_of_le_div (by positivity) hα₀ hα₀a k3)
        (by
          rw [eL, eB₃, show P₀.B₃ * (2 * ((R₀.L : ℝ) ^ 2 * (α₀ / 2))) = (P₀.B₃ * (R₀.L : ℝ) ^ 2) * α₀ by ring]
          exact small_of_le_div (by positivity) hα₀ hα₀a k4)
        (by
          rw [eL, eB₃, show (R₀.L : ℝ) ^ 2 * (P₀.B₃ * (2 * ((R₀.L : ℝ) ^ 2 * (α₀ / 2)))) =
            ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * (R₀.L : ℝ) ^ 2)) * α₀ by ring]
          exact small_of_le_div (by positivity) hα₀ hα₀a k5)
        (by
          rw [eL, eCmm, show P₀.Cmm * (K * ((R₀.L : ℝ) * α₁)) = (P₀.Cmm * (K * (R₀.L : ℝ))) * α₁ by ring]
          exact small_of_le_div hE0 hα₁ hα₁a k8)
        (by
          rw [eL, eCmm, show P₀.Cmm * (K * ((R₀.L : ℝ) * α₁)) = (P₀.Cmm * (K * (R₀.L : ℝ))) * α₁ by ring]
          exact small_of_le_div hE0 hα₁ hα₁a k9)
        (by
          rw [eL, eCmm, show (R₀.L : ℝ) * (P₀.Cmm * (K * ((R₀.L : ℝ) * α₁))) =
            ((R₀.L : ℝ) * (P₀.Cmm * (K * (R₀.L : ℝ)))) * α₁ by ring]
          exact small_of_le_div (by positivity) hα₁ hα₁a k10)
        (by
          rw [eL, eCmm, show C * ((R₀.L : ℝ) * (P₀.Cmm * (K * ((R₀.L : ℝ) * α₁)))) =
            (C * ((R₀.L : ℝ) * (P₀.Cmm * (K * (R₀.L : ℝ))))) * α₁ by ring]
          exact small_of_le_div (by positivity) hα₁ hα₁a k11)
        m hm1 hmj hmk Z hZX hZc
      refine ⟨hHm, hHU, fun W hW' => ?_⟩
      rcases hW' with rfl | rfl
      · exact ⟨hPm, hJm⟩
      · exact hW _ (Or.inr rfl)
  have hrep := hcond.toRep hD'
  exact ⟨hrep, ⟨U, movedRepForm S A' A, hrep⟩⟩

end RetainedSmallField
end CoreLean

end
