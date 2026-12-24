module

public import CoreLean.LACubeBound
public import CoreLean.LACubeCount

@[expose] public section

/-! # A cube constituent at one scale

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": the bound of the sum
`eq:cube-constituent-split` at one scale `j` from the bounds of `N_{□,j}` and of the terms of the three parts, summed
with `eq:domain-sum` (each point of `T^{(j)}` lies in the domains of a convergent sum) and the number of the points.

`scale_bound`: for the terms `A` of the sum at the scale `j`, the near terms `𝒩` with `Σ_{𝒩}w𝗇 = N`, `‖N‖ ≤ a`, and for
each of the parts `A ∩ 𝒩`, `𝒩 ∖ A`, `A ∖ 𝒩` bounds `K₁e^{−κd_j(X)}` of its terms `(j, X, z)` (`z ∈ X ∈ 𝐃_j`, `z ∈ Z`,
`d_j(X) ≥ D`) and `K₂` of its action terms `(j, z)` (`z ∈ Zs`):
`|Σ_A w𝖼| ≤ a + Σ_{parts}(K₁#Z·2⁸(2^{6·2^{10}} + 1)e^{−(κ−κ_c)D} + K₂#Zs)`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {S : SeqDom}

/-- The number `#Z·2⁸(2^{6·2^{10}} + 1)e^{−(κ − κ_c)D}` of the sums over the terms. -/
def tailCount (Z : Finset (Tor (ellT S.L S.mT))) (κ D : ℝ) : ℝ :=
  Z.card * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (-(κ - 2 ^ 9 * (6 * Real.log 2 + 1)) * D))

open Classical in
/-- **The bound of a cube constituent at one scale** (see the module documentation). -/
theorem scale_bound {j : ℕ} (hj : j ≤ S.k) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ)
    (A Nset : Finset (OldTerm S)) (w c nv : OldTerm S → ℂ) {NB : ℂ} (hN : ∑ τ ∈ Nset, w τ * nv τ = NB) {a : ℝ}
    (ha : ‖NB‖ ≤ a) (Z : Finset (Tor (ellT S.L S.mT))) (Zs : Finset (Site (SequenceAverages.N0 S)))
    (hscA : ∀ τ ∈ A, τ.scale = j) (hscN : ∀ τ ∈ Nset, τ.scale = j)
    (p : OldTerm S → Prop)
    {K₁b K₂b K₁d K₂d K₁d' K₂d' K₁e K₂e Db Dd Dd' De : ℝ} (h₁b : 0 ≤ K₁b) (h₂b : 0 ≤ K₂b) (h₁d : 0 ≤ K₁d)
    (h₂d : 0 ≤ K₂d) (h₁d' : 0 ≤ K₁d') (h₂d' : 0 ≤ K₂d') (h₁e : 0 ≤ K₁e) (h₂e : 0 ≤ K₂e)
    (hbt : ∀ X z, OldTerm.triple j X z ∈ A ∩ Nset → IsLocDomain S j X ∧ z ∈ X ∧ z ∈ Z ∧ Db ≤ linearSize S j X ∧
      ‖w (.triple j X z) * (c (.triple j X z) - nv (.triple j X z))‖ ≤ K₁b * Real.exp (-κ * linearSize S j X))
    (hbp : ∀ z, OldTerm.pair j z ∈ A ∩ Nset → z ∈ Zs ∧ ‖w (.pair j z) * (c (.pair j z) - nv (.pair j z))‖ ≤ K₂b)
    (hdt : ∀ X z, OldTerm.triple j X z ∈ (Nset \ A).filter p → IsLocDomain S j X ∧ z ∈ X ∧ z ∈ Z ∧
      Dd ≤ linearSize S j X ∧ ‖w (.triple j X z) * nv (.triple j X z)‖ ≤ K₁d * Real.exp (-κ * linearSize S j X))
    (hdp : ∀ z, OldTerm.pair j z ∈ (Nset \ A).filter p → z ∈ Zs ∧ ‖w (.pair j z) * nv (.pair j z)‖ ≤ K₂d)
    (hdt' : ∀ X z, OldTerm.triple j X z ∈ (Nset \ A).filter (fun τ => ¬ p τ) → IsLocDomain S j X ∧ z ∈ X ∧
      z ∈ Z ∧ Dd' ≤ linearSize S j X ∧
      ‖w (.triple j X z) * nv (.triple j X z)‖ ≤ K₁d' * Real.exp (-κ * linearSize S j X))
    (hdp' : ∀ z, OldTerm.pair j z ∈ (Nset \ A).filter (fun τ => ¬ p τ) → z ∈ Zs ∧
      ‖w (.pair j z) * nv (.pair j z)‖ ≤ K₂d')
    (het : ∀ X z, OldTerm.triple j X z ∈ A \ Nset → IsLocDomain S j X ∧ z ∈ X ∧ z ∈ Z ∧ De ≤ linearSize S j X ∧
      ‖w (.triple j X z) * c (.triple j X z)‖ ≤ K₁e * Real.exp (-κ * linearSize S j X))
    (hep : ∀ z, OldTerm.pair j z ∈ A \ Nset → z ∈ Zs ∧ ‖w (.pair j z) * c (.pair j z)‖ ≤ K₂e) :
    ‖∑ τ ∈ A, w τ * c τ‖ ≤ a + (K₁b * tailCount Z κ Db + K₂b * Zs.card) +
      ((K₁d * tailCount Z κ Dd + K₂d * Zs.card) + (K₁d' * tailCount Z κ Dd' + K₂d' * Zs.card)) +
      (K₁e * tailCount Z κ De + K₂e * Zs.card) := by
  have hs := split_bound A Nset w c nv hN (fun τ => ‖w τ * (c τ - nv τ)‖) (fun τ => ‖w τ * nv τ‖)
    (fun τ => ‖w τ * c τ‖) ha (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  refine hs.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_)
  · exact sum_oldTerms_le S hj hκ Db (A ∩ Nset) Z Zs _ h₁b h₂b
      (fun τ hτ => hscA τ (Finset.mem_inter.1 hτ).1) hbt hbp
  · rw [← Finset.sum_filter_add_sum_filter_not (Nset \ A) p]
    exact add_le_add
      (sum_oldTerms_le S hj hκ Dd ((Nset \ A).filter p) Z Zs _ h₁d h₂d
        (fun τ hτ => hscN τ (Finset.mem_sdiff.1 (Finset.mem_filter.1 hτ).1).1) hdt hdp)
      (sum_oldTerms_le S hj hκ Dd' ((Nset \ A).filter (fun τ => ¬ p τ)) Z Zs _ h₁d' h₂d'
        (fun τ hτ => hscN τ (Finset.mem_sdiff.1 (Finset.mem_filter.1 hτ).1).1) hdt' hdp')
  · exact sum_oldTerms_le S hj hκ De (A \ Nset) Z Zs _ h₁e h₂e
      (fun τ hτ => hscA τ (Finset.mem_sdiff.1 hτ).1) het hep

variable {N : ℕ} [NeZero N]

open Classical in
/-- The condition on a term of `𝒯` to enter `eq:cube-constituent` for the cube `k` of `𝒢_{m+1}`. -/
def InKCube {n : ℕ} (D : OldTermData S n) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (τ : OldTerm S) : Prop :=
  τ.Mem D ∧ TreatedByBox S D τ ∧ τ.scale ≤ S.k ∧
    ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0

open Classical in
/-- **The box term `𝖼^{Z_τ}_τ` of a term of `eq:cube-constituent`**, and `0` for the other terms. -/
def cubeTermValue {G : GaugeGroup N} {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (D : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) (τ : OldTerm S) : ℂ :=
  if hτ : InKCube D m k τ then
    boxInt Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h (cubeAp S m k.1 Θ H)
      (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H)
  else 0

open Classical in
/-- **`𝖪_□` is the sum over the scales `j ≤ n` of the sums over the terms of the scale `j`.** -/
theorem KCube_eq_sum_scales {G : GaugeGroup N} {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k)
    (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) :
    KCube Q D E β m k cZ h Θ H = ∑ j ∈ Finset.range (n + 1),
      ∑ τ ∈ (oldTerms_finite hnk D).toFinset.filter (fun τ => InKCube D m k τ ∧ τ.scale = j),
        termWeight β τ * cubeTermValue Q D E m k cZ h Θ H τ := by
  rw [KCube_eq_sum Q hnk D E β m k cZ h Θ H]
  -- the integrand vanishes off `InKCube`, and the terms of `𝒯` have scales at most `n`
  have e1 : ∀ τ ∈ (oldTerms_finite hnk D).toFinset,
      (if hτ : τ.Mem D ∧ TreatedByBox S D τ ∧ τ.scale ≤ S.k ∧
          ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0 then
        termWeight β τ * boxInt Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
          (cubeAp S m k.1 Θ H) (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H)
      else 0) = if InKCube D m k τ then termWeight β τ * cubeTermValue Q D E m k cZ h Θ H τ else 0 := by
    intro τ _
    unfold cubeTermValue InKCube
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := OldTerm.scale) (t := Finset.range (n + 1)) fun τ hτ => by
    have hτ' := (Finset.mem_filter.1 hτ).1
    rw [Set.Finite.mem_toFinset] at hτ'
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (OldTerm.scale_mem hτ').2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_filter]

/-- **The near term `𝗇_τ`** of a term of the near function of the cube `k` at scale `m` for the scale `j`, in the chart
`c₀'` of `□₀`, with `𝐀₁ = Ad_Θ(ζ̃_□𝓗)` and `δ𝐀 = Ad_Θ(ζ𝓗)`: for a term `(j, X, z)` the box integral of `𝐄̃_X`, for an
action term `(j, z)` that of `A(h^{(j)}_z, ·)`. -/
def nearValue {G : GaugeGroup N} {hG : G.LieInput} (Q : PairSetting hG S) (m : ℕ) (k : Fin 4 → Fin (stepQ S m))
    {j : ℕ} (hj : j ≤ S.k) (c₀' : ZoneChart S Q (cube0 S m k) j hj) (E : TermFamily (N := N) S)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (H : Form1 N (SequenceAverages.N0 S)) : OldTerm S → ℂ
  | .triple _ X z => boxInt Q (cube0 S m k) hj (nearTerm c₀' E X z) h (cubeFieldA S Θ (outerZeta S m k) H)
      (cubeFieldA S Θ ζ H)
  | .pair _ z => boxInt Q (cube0 S m k) hj (fun B => actionW (hBase S.L j z) (zoneE c₀' (dataL hG _ B))) h
      (cubeFieldA S Θ (outerZeta S m k) H) (cubeFieldA S Θ ζ H)

open Classical in
/-- **The near identity in the terms of `𝒯`**: with the weights `w_τ` of the terms and `β_j = Nβ_j^{ref}`,
`Σ_{τ ∈ 𝒩(□, j)}w_τ𝗇_τ` is the sum of `cube_terms_near_function`. -/
theorem sum_nearTerms_weight {G : GaugeGroup N} {hG : G.LieInput} (Q : PairSetting hG S) (m : ℕ)
    (k : Fin 4 → Fin (stepQ S m)) {j : ℕ} (hj : j ≤ S.k) (c₀' : ZoneChart S Q (cube0 S m k) j hj)
    (E : TermFamily (N := N) S) (β : ℕ → ℝ) {βref : ℝ} (hβ : β j = (N : ℝ) * βref)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (H : Form1 N (SequenceAverages.N0 S)) :
    ∑ τ ∈ nearTerms hj m k, termWeight β τ * nearValue Q m k hj c₀' E h Θ ζ H τ =
      ∑ p : {p // p ∈ nfPairs S hj m k},
        boxInt Q (cube0 S m k) hj (nearTerm c₀' E p.1.1 p.1.2) h (cubeFieldA S Θ (outerZeta S m k) H)
          (cubeFieldA S Θ ζ H) +
      ∑ z : {z // z ∈ zBox S m k j}, -(((N : ℝ) * βref : ℝ) : ℂ) *
        boxInt Q (cube0 S m k) hj (fun B => actionW (hBase S.L j z.1) (zoneE c₀' (dataL hG _ B))) h
          (cubeFieldA S Θ (outerZeta S m k) H) (cubeFieldA S Θ ζ H) := by
  rw [sum_nearTerms hj m k]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [termWeight, nearValue]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [termWeight, nearValue, hβ]

end RetainedSmallField
end CoreLean
