module

public import CoreLean.SS4a

@[expose] public section

/-! # `prop:space-stability`, SS4b: the ladder for `W_{μν}`

Proof of `prop:space-stability`(i), "The second entry": "The path `γ` followed by the bond at `x'` in the direction `μ`,
and the bond at `x` in that direction followed by the translate of `γ`, enclose `|x − x'|₁/a₀` plaquettes of `X`, so
that their transports differ by a factor `h ∈ G` with `|h − id| ≤ (|x − x'|₁/a₀)α₀(a₀/a)²`, and
`‖Ad_hZ − Z‖ ≤ 2‖h − id‖‖Z‖ ≤ 2√N|h − id|‖Z‖`; therefore
`‖Ad_{U(γ)}W_{μν}(x') − W_{μν}(x)‖ ≤ |x − x'|₁(‖∇_U𝐀‖_∞ + 2√Nα₀a₀a⁻²‖𝐀‖_∞)`," with
`W_{μν}(x) = Ad_{U(x, x + a₀e_μ)}𝐀_ν(x + a₀e_μ)`. With `LatticePaths.ladder` (the operator-norm bound `β` of the
plaquettes of `X`), `U(γ)U(x', x' + a₀e_μ) = h⁻¹U(x, x + a₀e_μ)U(γ')`, `γ'` the translate of `γ` by `e_μ`, and
`path_difference_le` along `γ'` (`ladder_W_le`): the bound is `a₀|γ|‖∇_U𝐀‖ + 2|γ|β‖𝐀‖`.
* `ladder_W_le`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

omit [NeZero N] in
theorem chain_isPath' {n : ℕ} [NeZero n] : ∀ {s : Site n} {γ : List (Bond n)}, Chain s γ → Transports.IsPath s γ
  | _, [], _ => trivial
  | _, _ :: γ, ⟨hb, hγ⟩ => ⟨hb, chain_isPath' (γ := γ) hγ⟩

variable (S : SeqDom)

/-- **The ladder for `W_{μν}`** (see the module documentation). -/
theorem ladder_W_le {X : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) (A : Form1 N (SequenceAverages.N0 S)) {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : Transports.IsPath x γ)
    (hLμ : LadderIn (fineSet S X) (unit _ μ) γ)
    (hLν : LadderIn (fineSet S X) (unit _ ν) (γ.map (Bond.shift · (unit _ μ))))
    (hb' : Transports.pend x γ + unit _ μ ∈ bondsOf (fineSet S X) ν) {β : ℝ} (hβ : 0 ≤ β)
    (hP : PlaqBound U (fineSet S X) β) :
    ‖Ad (U.hol γ) (Ad (U μ (Transports.pend x γ)) (A ν (Transports.pend x γ + unit _ μ))) -
        Ad (U μ x) (A ν (x + unit _ μ))‖ ≤
      a0 S * γ.length * supGradOn S X U A + 2 * (γ.length * β) * sup1On S X A := by
  set x' := Transports.pend x γ with hx'
  -- the ladder: `h = U(r_x)U(γ')(U(γ)U(r_{x'}))⁻¹` with `‖h − id‖ ≤ |γ|β`
  have hdv : (dvec μ true : Site (SequenceAverages.N0 S)) = unit _ μ := by simp [dvec]
  have hlad := ladder (hU.gauge) hβ hP μ true γ x (Transports.isPath_chain hγ) (by rw [hdv]; exact hLμ)
  rw [hdv] at hlad
  have hv1 : U.val ⟨x, μ, true⟩ = U μ x := by simp [Config.val]
  have hv2 : U.val ⟨endpt x γ, μ, true⟩ = U μ x' := by
    simp only [Config.val, ↓reduceIte]; rw [hx', Transports.pend_eq_endpt]
  rw [hv1, hv2] at hlad
  set γ' := γ.map (Bond.shift · (unit _ μ)) with hγ'
  set h : GLN := U μ x * U.hol γ' * (U.hol γ * U μ x')⁻¹ with hh
  have hhG : h ∈ G.carrier := by
    rw [hh]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hU μ x) (hU.hol_mem γ'))
      (G.carrier.inv_mem (G.carrier.mul_mem (hU.hol_mem γ) (hU μ x')))
  have hrel : U.hol γ * U μ x' = h⁻¹ * (U μ x * U.hol γ') := by rw [hh]; group
  -- the transported value at `x'`
  have hpath' : Transports.IsPath (x + unit _ μ) γ' := by
    have := chain_shift (unit _ μ) γ x (Transports.isPath_chain hγ)
    exact chain_isPath' this
  have hpend' : Transports.pend (x + unit _ μ) γ' = x' + unit _ μ := by
    rw [Transports.pend_eq_endpt, hγ', endpt_shift, hx', Transports.pend_eq_endpt]
  have hd := path_difference_le S U hU A (μ := ν) hpath' hLν
  rw [hpend', hγ', List.length_map] at hd
  set V' := Ad (U μ x) (Ad (U.hol γ') (A ν (x' + unit _ μ))) with hV'
  have e1 : Ad (U.hol γ) (Ad (U μ x') (A ν (x' + unit _ μ))) = Ad (h⁻¹) V' := by
    rw [← Ad_mul, hrel, Ad_mul, Ad_mul]
  have e2 : ‖V' - Ad (U μ x) (A ν (x + unit _ μ))‖ =
      ‖Ad (U.hol γ') (A ν (x' + unit _ μ)) - A ν (x + unit _ μ)‖ := by
    rw [hV', ← Ad_sub, GaugeGroup.opNorm_Ad (hU μ x)]
  have hnV' : ‖V'‖ ≤ sup1On S X A := by
    rw [hV', GaugeGroup.opNorm_Ad (hU μ x), GaugeGroup.opNorm_Ad (hU.hol_mem γ')]
    exact le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖A q.1 q.2‖) (a := (ν, x' + unit _ μ)) hb'
  -- `‖Ad_{h⁻¹}V' − V'‖ ≤ 2‖h⁻¹ − id‖‖V'‖`, `‖h⁻¹ − id‖ = ‖h − id‖`
  have hinv : ‖((h⁻¹ : GLN) : Mat) - 1‖ = ‖(h : Mat) - 1‖ := by
    have hu : ((h⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (G.carrier.inv_mem hhG)
    have e : ((h⁻¹ : GLN) : Mat) - 1 = -(((h⁻¹ : GLN) : Mat) * ((h : Mat) - 1)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [e, norm_neg, CStarRing.norm_mem_unitary_mul _ hu]
  have hAdh := MovedPlaquette.norm_sub_Ad_le G (G.carrier.inv_mem hhG) V'
  rw [hinv] at hAdh
  rw [e1]
  have htri := norm_sub_le_norm_sub_add_norm_sub (Ad (h⁻¹) V') V' (Ad (U μ x) (A ν (x + unit _ μ)))
  have k1 := mul_le_mul (mul_le_mul_of_nonneg_left hlad (by norm_num : (0 : ℝ) ≤ 2)) hnV' (norm_nonneg _)
    (by positivity)
  rw [norm_sub_rev] at hAdh
  rw [e2] at htri
  linarith only [htri, hAdh, hd, k1]

end RetainedSmallField
end CoreLean

end
