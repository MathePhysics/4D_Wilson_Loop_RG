/-
`lem:walk-cube`(iii) of BALABAN_CORE.tex, the transports, in the Lean model: on the cube, `𝐔 = (e^{iX})^u` on the bonds
near the domain, with a field `X` which satisfies the layered bounds (`RegField`), and the core's `V = id^{v⁻¹}` is
`triv^u`. Along a path `γ` of length `ℓ ≤ a_j` near a point of `Ω_j`, `Ad_{e^{iX}(γ)}` changes the norm by a factor of at
most `2` and differs from the identity by at most `12Lα₁ℓ/a_j` (`transports_near` with the trivial configuration), so
that `‖Ad_{𝐔(γ)}Z - Ad_{V(γ)}Z‖ ≤ 12Lα₁(ℓ/a_j)‖Z‖`; for the Hölder norms at the scale `j` this gives
`‖f‖^{(j)}_β ≤ ‖f‖^{V,(j)}_β + 12Lα₁‖f‖_∞` and conversely (`eq:unit-conversion`), and `‖f‖^{(j)}_β ≤ (a_j/a_k)^β‖f‖^{(k)}_β`.

* `isPath_chain`, `pend_eq_endpt`, `expMul_triv`, `regA_of_regField`;
* `cfgX_transport`, `gauge_transport`;
* `holderNorm_scale_le`, `holder_cmp_term`, `holderNorm_cmp`.
-/
module

public import CoreLean.HolderProduct
public import CoreLean.Transports
public import CoreLean.SFHolder
public import CoreLean.AverageLocality
public import CoreLean.ShortestPaths
public import CoreLean.RegularAverages
public import CoreLean.SFBoxGeom

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace Transports

open LatticePaths SFBox SFBox.SeqDomBox StraightExtension

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma isPath_chain : ∀ {s : Site n} {γ : List (Bond n)}, IsPath s γ → Chain s γ
  | _, [], _ => trivial
  | _, _ :: γ, ⟨hb, hγ⟩ => ⟨hb, isPath_chain (γ := γ) hγ⟩

lemma pend_eq_endpt : ∀ (s : Site n) (γ : List (Bond n)), pend s γ = endpt s γ
  | _, [] => rfl
  | _, b :: γ => pend_eq_endpt b.plus γ

/-- `e^{iX}·1 = e^{iX}`. -/
lemma expMul_triv (X : Form1 N n) : expMul 1 X (SmallPlaquettes.triv : Config N n) = cfgX X := by
  funext μ x
  simp [expMul, cfgX, SmallPlaquettes.triv]

/-- **The layered bounds of the field are those of `RegA`.** -/
lemma regA_of_regField (T : Lattices.SeqDom) {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    (h : RegField T X α₁) : RegA T.toDomSeq X α₁ := fun i _ μ x hx hx' => by
  rw [Lattices.SeqDom.mem_toDomSeq_Ω] at hx hx'
  have := h.hA i x μ hx hx'
  simpa only [Lattices.SeqDom.toDomSeq_L, div_eq_mul_inv] using this

/-- **`Ad_{e^{iX}(γ)}` along a short path near `Ω_j`**: the norm changes by a factor of at most `2`, and
`‖Ad_{e^{iX}(γ)}Z - Z‖ ≤ 12Lα₁(ℓ/a_j)‖Z‖`. -/
theorem cfgX_transport (T : Lattices.SeqDom) {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    (hX : RegField T X α₁) (hα : 32 * T.L * α₁ ≤ 1)
    (hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {j : ℕ} (hj : j ≤ T.k)
    {s : Site (SequenceAverages.N0 T)} {γ : List (Bond (SequenceAverages.N0 T))} (hγ : IsPath s γ)
    (hlen : γ.length ≤ T.L ^ j) {p z : Site (SequenceAverages.N0 T)} (hp : p = s ∨ ∃ b ∈ γ, p = b.site ∨ p = b.plus)
    (hz : T.ef z ∈ T.Ω j) (hpz : Blocks.dinf p z ≤ T.L ^ j) (Z : Mat) :
    (‖Ad ((cfgX X).hol γ) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Z‖ ≤ 2 * ‖Ad ((cfgX X).hol γ) Z‖) ∧
      ‖Ad ((cfgX X).hol γ) Z - Z‖ ≤ 12 * T.L * α₁ * (γ.length / (T.L : ℝ) ^ j) * ‖Z‖ := by
  have hU : ∀ μ x, (((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)) μ x : GLN) : Mat) ∈
      unitaryGroup (Fin N) ℂ := fun μ x => by simp [SmallPlaquettes.triv]
  have h := transports_near (S := T.toDomSeq) normLike_opNorm (by simpa using hRM) X SmallPlaquettes.triv hU
    (by simpa using hα) (regA_of_regField T hX) (by simpa using hj) hγ (by simpa using hlen) hp
    ((Lattices.SeqDom.mem_toDomSeq_Ω T).2 hz) (by simpa using hpz) Z
  rw [expMul_triv, SFBounds.hol_triv, Ad_one] at h
  simpa using h

/-- **The transports of `𝐔` and of `V = triv^u`** along a short path near `Ω_j` on whose bonds `𝐔 = (e^{iX})^u`, `u`
unitary: `‖Ad_{𝐔(γ)}Z - Ad_{V(γ)}Z‖ ≤ 12Lα₁(ℓ/a_j)‖Z‖`. -/
theorem gauge_transport (T : Lattices.SeqDom) {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    (hX : RegField T X α₁) (hα : 32 * T.L * α₁ ≤ 1)
    (hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {j : ℕ} (hj : j ≤ T.k)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    {s : Site (SequenceAverages.N0 T)} {γ : List (Bond (SequenceAverages.N0 T))} (hγ : IsPath s γ)
    (hagree : ∀ b ∈ γ, U.val b = ((cfgX X).gauge u).val b)
    (hlen : γ.length ≤ T.L ^ j) {p z : Site (SequenceAverages.N0 T)} (hp : p = s ∨ ∃ b ∈ γ, p = b.site ∨ p = b.plus)
    (hz : T.ef z ∈ T.Ω j) (hpz : Blocks.dinf p z ≤ T.L ^ j) (Z : Mat) :
    ‖Ad (U.hol γ) Z - Ad (((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u).hol γ) Z‖ ≤
      12 * T.L * α₁ * (γ.length / (T.L : ℝ) ^ j) * ‖Z‖ := by
  have hc := isPath_chain hγ
  have e1 : U.hol γ = (u s) * (cfgX X).hol γ * (u (endpt s γ))⁻¹ := by
    rw [hol_congr_of γ hagree, RegularAverages.hol_gauge _ u γ s hc]
  have e2 : ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u).hol γ = (u s) * (u (endpt s γ))⁻¹ := by
    rw [RegularAverages.hol_gauge _ u γ s hc, SFBounds.hol_triv, mul_one]
  rw [e1, e2, Ad_mul, Ad_mul, Ad_mul]
  set Z' := Ad (u (endpt s γ))⁻¹ Z
  have hZ' : ‖Z'‖ = ‖Z‖ := by
    have h1 := SupportCont.opNorm_Ad_unitary (hu (endpt s γ)) Z'
    have h2 : Ad (u (endpt s γ)) Z' = Z := by
      simp only [Z']; rw [← Ad_mul, mul_inv_cancel, Ad_one]
    rw [h2] at h1
    exact h1.symm
  have e3 : Ad (u s) (Ad ((cfgX X).hol γ) Z') - Ad (u s) Z' = Ad (u s) (Ad ((cfgX X).hol γ) Z' - Z') := by
    rw [Ad_sub]
  rw [e3, SupportCont.opNorm_Ad_unitary (hu s), ← hZ']
  exact (cfgX_transport T hX hα hRM hj hγ hlen hp hz hpz Z').2

/-- **The change of the scale of the Hölder norm**: `‖f‖^{(i)}_β ≤ (a_i/a_k)^β‖f‖^{(k)}_β` for `i ≤ k`, `β ≥ 0`. -/
theorem holderNorm_scale_le {ι : Type*} [Finite ι] {L i k : ℕ} (hL : 0 < L) (hik : i ≤ k) (U : Config N n) {β : ℝ}
    (hβ : 0 ≤ β) (f : ι → Site n → Mat) :
    holderNorm L i U β f ≤ ((L : ℝ) ^ i / (L : ℝ) ^ k) ^ β * holderNorm L k U β f := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hpow : (L : ℝ) ^ i ≤ (L : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hL) hik
  have hr0 : 0 < (L : ℝ) ^ i / (L : ℝ) ^ k := by positivity
  refine (holderNorm_le_iff (mul_nonneg (by positivity) holderNorm_nonneg)).2 fun c x x' γ hne hd hγ => ?_
  have hdk : Blocks.d1 x x' ≤ L ^ k := hd.trans (Nat.pow_le_pow_right hL hik)
  have h1 := le_holderNorm (U := U) (β := β) (f := f) c hne hdk hγ
  have hdpos : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast d1_pos hne
  have e : ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ i) ^ (-β) =
      ((L : ℝ) ^ i / (L : ℝ) ^ k) ^ β * ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) := by
    rw [show (Blocks.d1 x x' : ℝ) / (L : ℝ) ^ i = ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) *
        ((L : ℝ) ^ i / (L : ℝ) ^ k)⁻¹ by field_simp]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), inv_inv]
    ring
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **`eq:unit-conversion` at the scale `i`**: if on every pair which enters and at which `f` does not vanish at the second
site the shortest paths run on bonds where `𝐔 = (e^{iX})^u` and start within `a_i` of a point of `Ω_i`, then the Hölder
norms with the transports of `𝐔` and of `V = triv^u` differ by at most `12Lα₁‖f‖_∞`. -/
theorem holderNorm_cmp (T : Lattices.SeqDom) {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    (hX : RegField T X α₁) (hα0 : 0 ≤ α₁) (hα : 32 * T.L * α₁ ≤ 1)
    (hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {i : ℕ} (hi : i ≤ T.k)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (f : Site (SequenceAverages.N0 T) → Mat) {F : ℝ} (hF : ∀ x, ‖f x‖ ≤ F)
    (hpairs : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ i →
      IsShortest x x' γ → f x' ≠ 0 →
        (∀ b ∈ γ, U.val b = ((cfgX X).gauge u).val b) ∧ ∃ z, T.ef z ∈ T.Ω i ∧ Blocks.dinf x z ≤ T.L ^ i) :
    holderNorm T.L i U β (fun (_ : Unit) => f) ≤
        holderNorm T.L i ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β (fun (_ : Unit) => f) +
          12 * T.L * α₁ * F ∧
      holderNorm T.L i ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β (fun (_ : Unit) => f) ≤
        holderNorm T.L i U β (fun (_ : Unit) => f) + 12 * T.L * α₁ * F := by
  have hL : 0 < T.L := T.Lpos
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  set V := (SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u
  have hK : 0 ≤ 12 * (T.L : ℝ) * α₁ * F := by positivity
  -- the difference of the transported values
  have key : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ i →
      IsShortest x x' γ → ‖Ad (U.hol γ) (f x') - Ad (V.hol γ) (f x')‖ ≤
        ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * (12 * T.L * α₁ * F) := by
    intro x x' γ hne hd hγ
    have ht0 : 0 < (Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i := by
      have := d1_pos hne; positivity
    have ht1 : (Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hd
    have htb : (Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i ≤ ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β := by
      have := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1
      rwa [Real.rpow_one] at this
    by_cases hf : f x' = 0
    · have hA0 : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
      rw [hf, hA0, hA0, sub_self, norm_zero]
      exact mul_nonneg (by positivity) hK
    obtain ⟨hag, z, hz, hxz⟩ := hpairs x x' γ hne hd hγ hf
    obtain ⟨hpath, -, hglen⟩ := hγ
    have h := gauge_transport T hX hα hRM hi U u hu hpath hag (by rw [hglen]; exact hd) (Or.inl rfl) hz hxz (f x')
    rw [hglen] at h
    calc _ ≤ 12 * T.L * α₁ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) * ‖f x'‖ := h
      _ ≤ 12 * T.L * α₁ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * F := by
          have h12 : 0 ≤ 12 * (T.L : ℝ) * α₁ := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left htb h12) (hF x') (norm_nonneg _) (by positivity)
      _ = _ := by ring
  constructor
  · refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg hK)).2 fun c x x' γ hne hd hγ => ?_
    rw [term_le_iff hne hL]
    have h1 := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := V) (β := β) hL () hne hd hγ
    have h2 := key x x' γ hne hd hγ
    have e : Ad (U.hol γ) (f x') - f x = (Ad (V.hol γ) (f x') - f x) + (Ad (U.hol γ) (f x') - Ad (V.hol γ) (f x')) := by
      abel
    show ‖Ad (U.hol γ) (f x') - f x‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * holderNorm T.L i V β (fun (_ : Unit) => f) +
          ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * (12 * T.L * α₁ * F) := add_le_add h1 h2
      _ = _ := by ring
  · refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg hK)).2 fun c x x' γ hne hd hγ => ?_
    rw [term_le_iff hne hL]
    have h1 := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := U) (β := β) hL () hne hd hγ
    have h2 := key x x' γ hne hd hγ
    have e : Ad (V.hol γ) (f x') - f x = (Ad (U.hol γ) (f x') - f x) - (Ad (U.hol γ) (f x') - Ad (V.hol γ) (f x')) := by
      abel
    show ‖Ad (V.hol γ) (f x') - f x‖ ≤ _
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * holderNorm T.L i U β (fun (_ : Unit) => f) +
          ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * (12 * T.L * α₁ * F) := add_le_add h1 h2
      _ = _ := by ring

end Transports
end CoreLean

end
