module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalForms
public import CoreLean.WilsonLoop.Core.RegularRealPoints
import CoreLean.WilsonLoop.Core.AffinePairRepresentative

/-!
# The comparison of a local change of base, in the forms of the family

The data of Supplement `lem:change-of-base` at a real point of a regular family agree with the
field `U`, the move `A` and the forms `𝔰 = (K, ψ, p)` of the family near the sites of `S` only, and
carry `K` with its diagonal set to `0`.  The comparison of part (iii) is stated for the averages
formed from the data.  At the bonds based in `S` it is the comparison of the averages formed from
`U`, `A` and `𝔰`, with the same forms `(K_Δ, ψ_Δ, p_Δ)`.

## Main definitions

* `SecondEntryForms.atConfig`: the forms `(K, ψ, p'')` of the second entry of `(K, ψ, p)` at `U`,
  read at a second configuration `U'`, on the whole torus.

## Main statements

* `SecondEntryForms.atConfig_eq`: on the whole torus, `atConfig` is `withConfig` applied to the
  original second entry.
* `SecondEntryForms.secondEntry_atConfig`: the second entry is unchanged.
* `SecondEntryForms.secondEntry_add`: the second entry is additive in the forms.
* `SecondEntryForms.secondEntry_congr_stencil`, `SecondEntryForms.withConfig_p_congr_stencil_on`:
  the second entry and the remainder at an interior bond read the same values of the configuration,
  `K` and `ψ`. At the bond the second entry also reads `p` and the remainder reads `𝐉`.
* `ChangeOfBase.Data.comparison_of_local`: the comparison for `U`, `A` and `𝔰`.

## Implementation notes

For the forms of a pair of run B, `SecondEntryForms.atConfig` at the configuration of the pair gives
the three forms of `BaseForms.atCfg` by definition (`BaseForms.toSecondEntryForms_atCfg`).
For a correction with zero first form, `BaseForms.atCfg_p_comb_one` identifies the third form
at the unchanged configuration.

`ChangeOfBase.Data.Comparison` is a hypothesis of the main statement; `exists_changeOfBase` supplies
it.  The identities of `K` are stated for two different directions, since the diagonal of the `K` of
the family is arbitrary.  The size of the forms `(K_Δ, ψ_Δ, p_Δ)` is that of the comparison, with
the transports of the average `M(U)` of the field of the data.

## References

Supplement `eq:pull-back`, `lem:change-of-base`(iii), `lem:regular-real-points`(iii).
Core `def:local-divergence-form`, `lem:activity-term`(b).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean.WilsonLoop

open MultiscaleAverages RelativeAverage AverageHolo SpaceStability LatticePaths LatticeKappa
  Transports Blocks

variable {N : ℕ}

/-! ### Forms read at a second configuration -/

namespace SecondEntryForms

variable {n : ℕ}

/-- **The forms `(K, ψ, p'')` of a second entry read at a second configuration** (Supplement
`lem:change-of-base`): `p'' = p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ` on the whole torus. -/
def atConfig (F : SecondEntryForms N n) (a : ℂ) (U U' : Config N n) : SecondEntryForms N n :=
  ⟨F.K, F.ψ, F.p + (Ds2 a U F.K - Ds2 a U' F.K) + (D0 a U F.ψ - D0 a U' F.ψ)⟩

@[simp] theorem atConfig_K (F : SecondEntryForms N n) (a : ℂ) (U U' : Config N n) :
    (F.atConfig a U U').K = F.K := rfl

@[simp] theorem atConfig_ψ (F : SecondEntryForms N n) (a : ℂ) (U U' : Config N n) :
    (F.atConfig a U U').ψ = F.ψ := rfl

theorem atConfig_p (F : SecondEntryForms N n) (a : ℂ) (U U' : Config N n) :
    (F.atConfig a U U').p =
      F.p + (Ds2 a U F.K - Ds2 a U' F.K) + (D0 a U F.ψ - D0 a U' F.ψ) := rfl

/-- On the whole torus, the forms of Supplement `lem:change-of-base` read at `U'` are obtained by
reconstructing the remainder at `U'` from the second entry at `U`. Every bond is interior. -/
theorem atConfig_eq [NeZero n] (F : SecondEntryForms N n) (a : ℂ) (U U' : Config N n) :
    F.atConfig a U U' = F.withConfig a U' univ (fun b ↦ F.secondEntry a U b.1.1 b.1.2) := by
  refine SecondEntryForms.ext rfl rfl ?_
  funext μ x
  simp only [withConfig_p_of_mem (mem_innerBondsIn_univ (μ, x)), atConfig_p, secondEntry,
    Pi.add_apply, Pi.sub_apply]
  abel

/-- **The second entry is the same** (Supplement `lem:change-of-base`): `(K, ψ, p'')` at `U'` has
the second entry of `(K, ψ, p)` at `U`. -/
@[simp]
theorem secondEntry_atConfig (F : SecondEntryForms N n) (a : ℂ) (U U' : Config N n) :
    (F.atConfig a U U').secondEntry a U' = F.secondEntry a U := by
  simp only [secondEntry, atConfig]
  abel

/-- The second entry is additive in the forms. -/
theorem secondEntry_add (F F' : SecondEntryForms N n) (a : ℂ) (U : Config N n) :
    (F + F').secondEntry a U = F.secondEntry a U + F'.secondEntry a U := by
  simp only [secondEntry, add_K, add_ψ, add_p, Ds2_add, D0_add]
  abel

end SecondEntryForms

namespace BaseForms

open Lattices PairConcrete

variable {S : SeqDom}

/-- The forms of a pair read at its configuration (Supplement `lem:regular-real-points`), in the
notation of the second entry. -/
theorem toSecondEntryForms_atCfg (F : BaseForms N S) (U : Config N (SequenceAverages.N0 S)) :
    (F.atCfg U).toSecondEntryForms =
      F.toSecondEntryForms.atConfig (aC S) U (F.cfg U) :=
  rfl

/-- For a correction `D` without first form, the third form of `P + D` over `V`, read at its
configuration (Supplement `lem:regular-real-points`(iii)), is that of the sum of the two triples of
forms of the second entry, read at the configuration of `P` over `V`. -/
theorem atCfg_p_comb_one {P D : BaseForms N S} {V : Config N (SequenceAverages.N0 S)}
    (hD : D.A = 0) :
    ((P.comb 1 D).atCfg V).p =
      ((P.toSecondEntryForms + D.toSecondEntryForms).atConfig (aC S) V (P.cfg V)).p := by
  have hK : (P.comb 1 D).K = P.K + D.K :=
    funext fun μ ↦ funext fun ν ↦ funext fun x ↦ congrArg (P.K μ ν x + ·) (one_smul ℂ _)
  have hψ : (P.comb 1 D).ψ = P.ψ + D.ψ :=
    funext fun x ↦ congrArg (P.ψ x + ·) (one_smul ℂ _)
  have hp : (P.comb 1 D).p = P.p + D.p :=
    funext fun μ ↦ funext fun x ↦ congrArg (P.p μ x + ·) (one_smul ℂ _)
  simp only [BaseForms.atCfg, BaseForms.cfg_comb_of_A_eq_zero hD, hK, hψ, hp]
  rfl

end BaseForms

/-! ### The values read by a second entry at a bond -/

/-- `D_U ψ` at the bond `(μ, x)` reads `U` at this bond and `ψ` at its two ends. -/
theorem D0_congr_stencil {n : ℕ} {a : ℂ} {U U' : Config N n} {ψ ψ' : Form0 N n}
    {μ : Fin 4} {x : Site n} (hU : U μ x = U' μ x) (hψ : ψ x = ψ' x)
    (hψ' : ψ (x + unit n μ) = ψ' (x + unit n μ)) : D0 a U ψ μ x = D0 a U' ψ' μ x := by
  simp only [D0, Dfw, hU, hψ, hψ']

namespace SecondEntryForms

variable {n : ℕ} [NeZero n] {F F' : SecondEntryForms N n} {a : ℂ} {U U' : Config N n}
  {μ : Fin 4} {x : Site n}

/-- **The second entry `D^*_U K + D_U ψ + p` at one bond `(μ, x)`** (Core
`def:local-divergence-form`) reads `U` at the bond and at the bonds `(ν, x - e_ν)`, `ν ≠ μ`, the
components `K_{νμ}`, `ν ≠ μ`, at `x` and `x - e_ν`, the values of `ψ` at the two ends of the bond,
and `p` at the bond. -/
theorem secondEntry_congr_stencil (hU : U μ x = U' μ x)
    (hU' : ∀ ν, ν ≠ μ → U ν (x - unit n ν) = U' ν (x - unit n ν))
    (hK : ∀ ν, ν ≠ μ → F.K ν μ x = F'.K ν μ x ∧
      F.K ν μ (x - unit n ν) = F'.K ν μ (x - unit n ν))
    (hψ : F.ψ x = F'.ψ x) (hψ' : F.ψ (x + unit n μ) = F'.ψ (x + unit n μ))
    (hp : F.p μ x = F'.p μ x) : F.secondEntry a U μ x = F'.secondEntry a U' μ x := by
  simp only [secondEntry, Pi.add_apply, Ds2_congr_stencil hU' hK, D0_congr_stencil hU hψ hψ', hp]

/-- At an interior bond of `X`, the remainder `p'' = 𝐉 - D^*_U K - D_U ψ` (Supplement
`lem:change-of-base`) reads `U`, `K` and `ψ` on the stencil of the second entry and `𝐉` at the bond.
At every other bond the remainder vanishes. -/
theorem withConfig_p_congr_stencil_on {X : Finset (Site n)}
    {J J' : bondsIn X → Matrix (Fin N) (Fin N) ℂ} (hU : U μ x = U' μ x)
    (hU' : ∀ ν, ν ≠ μ → U ν (x - unit n ν) = U' ν (x - unit n ν))
    (hK : ∀ ν, ν ≠ μ → F.K ν μ x = F'.K ν μ x ∧
      F.K ν μ (x - unit n ν) = F'.K ν μ (x - unit n ν))
    (hψ : F.ψ x = F'.ψ x) (hψ' : F.ψ (x + unit n μ) = F'.ψ (x + unit n μ))
    (hJ : ∀ hb : (μ, x) ∈ bondsIn X, J ⟨(μ, x), hb⟩ = J' ⟨(μ, x), hb⟩) :
    (F.withConfig a U X J).p μ x = (F'.withConfig a U' X J').p μ x := by
  by_cases hb : (μ, x) ∈ innerBondsIn X
  · simp only [withConfig_p_of_mem hb, hJ (innerBondsIn_subset_bondsIn X hb),
      Ds2_congr_stencil hU' hK, D0_congr_stencil hU hψ hψ']
  · simp only [withConfig_p_of_notMem hb]

/-- On the whole torus the remainder `p''` of Supplement `lem:change-of-base` reads the
configuration `U`, `K` and `ψ` on the stencil of the second entry and `𝐉` at the bond. -/
theorem withConfig_p_congr_stencil {J J' : bondsIn (univ : Finset (Site n)) →
      Matrix (Fin N) (Fin N) ℂ} (hU : U μ x = U' μ x)
    (hU' : ∀ ν, ν ≠ μ → U ν (x - unit n ν) = U' ν (x - unit n ν))
    (hK : ∀ ν, ν ≠ μ → F.K ν μ x = F'.K ν μ x ∧
      F.K ν μ (x - unit n ν) = F'.K ν μ (x - unit n ν))
    (hψ : F.ψ x = F'.ψ x) (hψ' : F.ψ (x + unit n μ) = F'.ψ (x + unit n μ))
    (hJ : ∀ hb : (μ, x) ∈ bondsIn univ, J ⟨(μ, x), hb⟩ = J' ⟨(μ, x), hb⟩) :
    (F.withConfig a U univ J).p μ x = (F'.withConfig a U' univ J').p μ x :=
  withConfig_p_congr_stencil_on hU hU' hK hψ hψ' hJ

end SecondEntryForms

/-! ### The comparison -/

namespace ChangeOfBase.Data

variable {h m k : ℕ} [NeZero h] [NeZero m] {G : GaugeGroup N} {β c : ℝ}
  (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "coarse" => grid h m k
local notation "a₋₁" => Scales.spacing (grid h m (k + 1)) 0
local notation "a₀" => Scales.spacing (grid h m k) 0
local notation "M₁" => firstAverage (h := h) (m := m) (k := k) (fun _ ↦ True)
  (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

variable {D}

/-- A second entry at a bond from a site of `S` (Supplement `lem:change-of-base`(iii)) reads the
configuration, the off-diagonal components of `K` and the values of `ψ` at the sites of `S` and next
to them, and `p` at the bond. -/
theorem secondEntry_congr_of_nbhd {T T' : SecondEntryForms N Coarse} {W W' : Config N Coarse}
    {a : ℂ} {y : Site Coarse} (hy : y ∈ D.S) {μ : Fin 4}
    (hW : ∀ z ∈ D.nbhd, ∀ ν, W ν z = W' ν z)
    (hK : ∀ z ∈ D.nbhd, ∀ ν κ, ν ≠ κ → T.K ν κ z = T'.K ν κ z)
    (hψ : ∀ z ∈ D.nbhd, T.ψ z = T'.ψ z) (hp : T.p μ y = T'.p μ y) :
    T.secondEntry a W μ y = T'.secondEntry a W' μ y :=
  SecondEntryForms.secondEntry_congr_stencil (hW _ (D.mem_nbhd hy) μ)
    (fun ν _ ↦ hW _ (D.sub_mem_nbhd hy ν) ν)
    (fun ν hν ↦ ⟨hK _ (D.mem_nbhd hy) ν μ hν, hK _ (D.sub_mem_nbhd hy ν) ν μ hν⟩)
    (hψ _ (D.mem_nbhd hy)) (hψ _ (D.add_mem_nbhd hy μ)) hp

variable (D)

/-- **The comparison of the change of base, in the forms of the family** (Supplement
`lem:change-of-base`(iii), for the application in `lem:regular-real-points`(iii)).  Let the field
and the move of the data agree with `U` and `A` on the bonds of the fine set, and let the forms of
the data be `𝔰 = (K, ψ, p)` with the diagonal of `K` set to `0`.  Put `U' = e^{ia_{-1}A}U`,
`𝔰'' = (K, ψ, p'')` with `p'' = p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ`, and
`V = e^{ia₀Y_U(A)}M(U)`.  The comparison of the data is assumed here (expected from
`lem:change-of-base`(iii)).  Its forms `𝔰_Δ = (K_Δ, ψ_Δ, p_Δ)`, with the bound of their five numbers
there, satisfy at the bonds from the sites of `S`, with `v` the site factors of the data:

* the second entry of the averages of `𝔰''` at `U'`, formed at `M(U')`, is the transform by `v` of
  the second entry `𝐉_v` of `Π𝔰 + 𝔰_Δ`, formed at `M(U)`;
* the averages of `K`, for two different directions, and of `ψ` at `U'` are the transforms by `v`
  of the first two forms of `Π𝔰 + 𝔰_Δ`;
* the average `𝓛(U')ᵀp''` is the transform by `v` of the third form of the pair `(V, 𝐉_v)`. -/
theorem comparison_of_local (U : Config N Fine) (A : Form1 N Fine) (F : SecondEntryForms N Fine)
    {C : ℝ} (hF : D.F = F.offDiag) (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A A)
    (hD : D.Comparison C) :
    ∃ Δ : SecondEntryForms N Coarse,
      Δ.IsFormOf G a₀ D.avgU univ (fun b ↦ Δ.secondEntry a₀ D.avgU b.1.1 b.1.2) ∧
      Δ.IsOfSizeOn (S := coarse) D.avgU univ univ D.j β
        (C * (a₀ / (coarse).spacing D.j) ^ min β (1 - β) * D.ρ * D.γ) ∧
      ∀ y ∈ D.S, ∀ μ,
        (averageForms (expMul a₋₁ A U) (F.atConfig a₋₁ U (expMul a₋₁ A U))).secondEntry a₀
            (M₁ (expMul a₋₁ A U)) μ y =
          Ad (D.v y) ((averageForms U F + Δ).secondEntry a₀ (M₁ U) μ y) ∧
        (∀ ν, μ ≠ ν →
          (averageForms (expMul a₋₁ A U) (F.atConfig a₋₁ U (expMul a₋₁ A U))).K μ ν y =
            Ad (D.v y) ((averageForms U F + Δ).K μ ν y)) ∧
        (averageForms (expMul a₋₁ A U) (F.atConfig a₋₁ U (expMul a₋₁ A U))).ψ y =
          Ad (D.v y) ((averageForms U F + Δ).ψ y) ∧
        (averageForms (expMul a₋₁ A U) (F.atConfig a₋₁ U (expMul a₋₁ A U))).p μ y =
          Ad (D.v y) (((averageForms U F + Δ).withConfig a₀
            (expMul a₀ (firstMovedField U a₋₁ A) (M₁ U)) univ
            (fun b ↦ (averageForms U F + Δ).secondEntry a₀ (M₁ U) b.1.1 b.1.2)).p μ y) := by
  obtain ⟨Δ, Jv, hform, hsize, H⟩ := hD
  obtain ⟨-, hcfg⟩ := D.local_firstAverages_eq U A hU hA
  have hforms {z} (hz : z ∈ D.nbhd) := D.averageForms_eq_of_local U A F hF hU hA hz
  -- the averaged forms at `U`, with `𝔰_Δ` added
  have hK (z) (hz : z ∈ D.nbhd) (ν κ) (hνκ : ν ≠ κ) :
      (averageForms D.U D.F + Δ).K ν κ z = (averageForms U F + Δ).K ν κ z :=
    congrArg (· + Δ.K ν κ z) (((hforms hz).1.1 ν κ).trans
      ((averageForms U F).offDiag_K_of_ne hνκ z))
  have hψ (z) (hz : z ∈ D.nbhd) :
      (averageForms D.U D.F + Δ).ψ z = (averageForms U F + Δ).ψ z :=
    congrArg (· + Δ.ψ z) (hforms hz).1.2.1
  -- the averaged forms at `U'`
  have hK' (z) (hz : z ∈ D.nbhd) (ν κ) (hνκ : ν ≠ κ) : D.movedForms.K ν κ z =
      (averageForms (expMul a₋₁ A U) (F.atConfig a₋₁ U (expMul a₋₁ A U))).K ν κ z :=
    ((hforms hz).2.1 ν κ).trans (SecondEntryForms.offDiag_K_of_ne _ hνκ z)
  have hψ' (z) (hz : z ∈ D.nbhd) : D.movedForms.ψ z =
      (averageForms (expMul a₋₁ A U) (F.atConfig a₋₁ U (expMul a₋₁ A U))).ψ z :=
    (hforms hz).2.2.1
  refine ⟨Δ, hform, hsize, fun y hy μ ↦ ?_⟩
  have hy' := D.mem_nbhd hy
  obtain ⟨e, eJ, eK, eψ, ep⟩ := H y hy μ
  have hp' : D.movedForms.p μ y =
      (averageForms (expMul a₋₁ A U) (F.atConfig a₋₁ U (expMul a₋₁ A U))).p μ y :=
    (hforms hy').2.2.2 μ
  -- the current `𝐉_v` is the second entry of `Π𝔰 + 𝔰_Δ`
  have hJ : Jv μ y = (averageForms U F + Δ).secondEntry a₀ (M₁ U) μ y := by
    refine Eq.trans ?_ (secondEntry_congr_of_nbhd hy (fun z hz ν ↦ ((hcfg z hz).2 ν).1) hK hψ
      (congrArg (· + Δ.p μ y) ((hforms hy').1.2.2 μ)))
    rw [SecondEntryForms.secondEntry_add]
    exact (sub_eq_iff_eq_add'.1 eJ)
  have hV (z) (hz : z ∈ D.nbhd) (ν) :
      D.V ν z = expMul a₀ (firstMovedField U a₋₁ A) (M₁ U) ν z := by
    have h₁ : D.avgU ν z = M₁ U ν z := ((hcfg z hz).2 ν).1
    have h₂ := ((hcfg z hz).2 ν).2.2
    exact congrArg₂ (fun X W ↦ expU ((Complex.I * (a₀ : ℂ)) • X) * W) h₂ h₁
  refine ⟨?_, fun ν hν ↦ ?_, ?_, ?_⟩
  · rw [← hJ, ← e]
    exact (secondEntry_congr_of_nbhd hy (fun z hz ν ↦ ((hcfg z hz).2 ν).2.1) hK' hψ' hp').symm
  · rw [← hK' y hy' μ ν hν, eK, hK y hy' μ ν hν]
  · rw [← hψ' y hy', eψ, hψ y hy']
  · rw [← hp', ep]
    exact congrArg (Ad (D.v y)) (SecondEntryForms.withConfig_p_congr_stencil (hV y hy' μ)
      (fun ν _ ↦ hV _ (D.sub_mem_nbhd hy ν) ν)
      (fun ν hν ↦ ⟨hK y hy' ν μ hν, hK _ (D.sub_mem_nbhd hy ν) ν μ hν⟩)
      (hψ y hy') (hψ _ (D.add_mem_nbhd hy μ)) fun _ ↦ hJ)

end ChangeOfBase.Data

end CoreLean.WilsonLoop
