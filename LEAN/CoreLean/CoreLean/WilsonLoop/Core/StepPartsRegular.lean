module

public import CoreLean.WilsonLoop.Core.StepParts
public import CoreLean.WilsonLoop.Core.ReadRegular
public import CoreLean.WilsonLoop.Core.CollectedRegroup

@[expose] public section

/-!
# The regular, the `𝐑`-, and the collected terms as parts of a boundary term

Core, `eq:new-boundary-term` and `def:collection`(ii): the terms which the new boundary term of `X` subtracts from `P(X)`, and the collected boundary terms, are functions
of the pair on `X^♮ ∩ W`. Here `U ω` are the background fields, and the arguments are `((U, J(U)), r, h)`.

* `HasPart.regular`, `HasPart.rTerm`: the sum of regular terms of a domain, and an `𝐑`-term.
* `IsCollectedBound`: a bound of the sums of the collected terms.
* `HasPart.collected`: the collected boundary term of a family of `𝐑`-terms.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- The number `b` bounds the sum of `ϱ e^{-κd_i(X')}` over every set of domains `X'` of the scale `i` which are collected at the domain `Xh` of the scale `m = i + D`. -/
def IsCollectedBound (C : CubeSystem) {i D m : ℕ} (hi : i ≤ C.k) (hD : i + D = m) (hm : m ≤ C.k) (Xh : Finset (C.pi m hm).Idx) (ϱ κ b : ℝ) : Prop :=
  ∀ s ⊆ Cubes.domains (C.pi i hi).num, (∀ X' ∈ s, X' ∈ C.collectedFrom i D (hD ▸ hm) (hD ▸ Xh)) → ∑ X' ∈ s, ϱ * Real.exp (-κ * (C.pi i hi).linSize X') ≤ b

/-- **A multiple of a part** by a number of modulus at most `1`. -/
theorem IsReadPart.smul {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {P : Type*} {Y W : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {A : Finset (Site n)}
    {Dat : ScaleForms N n → P → Set (BdArgs N n j Y)} {val : ScaleForms N n → P → BdArgs N n j Y → ℂ} {b : ℝ} (h : IsReadPart G W Rb A Dat val b) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsReadPart G W Rb A Dat (fun F p t => c * val F p t) b where
  holo F p φ hu hφ hm := (differentiableOn_const c).mul ((h.holo F p) φ hu hφ hm)
  gauge F p hF t ht hr u hu t' ht' ha := congrArg (c * ·) (h.gauge F p hF t ht hr u hu t' ht' ha)
  rotated F p q r s f hs ht ht' h1 h2 := congrArg (c * ·) (h.rotated F p q r s f hs ht ht' h1 h2)
  norm_le F p t ht := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.norm_le F p t ht))

namespace HasPart

section Terms

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {P : Type*} {Y W : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {A : Finset (Site n)}
  {𝒜 : ScaleForms N n → P → Set (BdArgs N n j Y)} {Ω : Type*} {F : Ω → ScaleForms N n} {p : Ω → P} {t : Ω → BdArgs N n j Y} {free : Prop} {z : Ω → ℂ} {b : ℝ}

theorem smul (h : HasPart G W Rb A 𝒜 F p t free z b) {c : ℂ} (hc : ‖c‖ ≤ 1) : HasPart G W Rb A 𝒜 F p t free (fun ω => c * z ω) b := by
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h
  exact ⟨_, _, h1.smul hc, h2, fun ω => congrArg (c * ·) (h3 ω), fun hf F p p' =>
    ⟨(h4 hf F p p').1, congrArg (fun f : BdArgs N n j Y → ℂ => fun t => c * f t) (h4 hf F p p').2⟩⟩

variable {a : ℂ} {hG : G.LieInput} {U : Ω → Config N n} {r : Ω → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Ω → Fin j → Form1 N n} {π : CubeGrid n}

/-- **The regular terms of a domain** at the background. -/
theorem regular {c : CubeGrid n} {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ κ : ℝ} (hE : E.IsReadRegular G 𝔘 E₀ κ)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hY : π.unionSites X ⊆ Y) (hW : π.unionSites X ⊆ W) (s : Finset c.Idx) (hs : s ⊆ c.pointsIn (π.unionSites X))
    (h𝒜 : ∀ F p, ∀ t ∈ 𝒜 F p, t.1.restrict hY ∈ 𝔘 X) :
    HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), r ω, h ω)) free (fun ω => ∑ z ∈ s, E X (PairOn.ofCurrent a hG (π.unionSites X) (U ω)) z)
      (#s * (E₀ * Real.exp (-κ * π.linSize X))) :=
  ⟨_, _, IsReadPart.regular hE hX hY hW s hs Rb A, fun F p t ht => h𝒜 F p t ht, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- **A term of the operation** at the background. -/
theorem rTerm {ρ : CubeGrid n} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 ρ ϱ κ)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hY : R.sites X ⊆ Y) (hW : R.sites X ⊆ W) (h𝒜 : ∀ F p, ∀ t ∈ 𝒜 F p, t.1.restrict hY ∈ R.domain X) :
    HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), r ω, h ω)) free (fun ω => R X (PairOn.ofCurrent a hG (R.sites X) (U ω)))
      (ϱ * Real.exp (-κ * π.linSize X)) :=
  ⟨_, _, IsReadPart.rTerm hR hX hY hW Rb A, fun F p t ht => h𝒜 F p t ht, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

end Terms

section Collected

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {P : Type*} {i : ℕ} {Y W : Finset (Site C.size)} {Rb : Fin i → Set (Fin 4 × Site C.size)} {A : Finset (Site C.size)}
  {𝒜 : ScaleForms N C.size → P → Set (BdArgs N C.size i Y)} {Ω : Type*} {F : Ω → ScaleForms N C.size} {p : Ω → P} {free : Prop} {a : ℂ} {hG : G.LieInput}
  {U : Ω → Config N C.size} {r : Ω → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Ω → Fin i → Form1 N C.size}

/-- **The collected boundary term** at the background: the terms of the sum whose sets lie in `X̂` are parts, the others vanish. -/
theorem collected {j : ℕ} {hj : j ≤ C.k} {R : RTermFamily N (C.pi j hj)} {𝔘 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N (R.sites X))} {ρ : CubeGrid C.size} {ϱ κ : ℝ}
    (hR : R.IsBounded G 𝔘 ρ ϱ κ) (hϱ : 0 ≤ ϱ) {n' : ℕ} (ℓ : Label C n') {m D : ℕ} (hD : j + D = m) (hm : m ≤ C.k) (Xh : Finset (C.pi m hm).Idx)
    (hY : (C.pi m hm).unionSites Xh ⊆ Y)
    (hW : ∀ X ∈ Cubes.domains (C.pi j hj).num, (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj → R.sites X ⊆ (C.pi m hm).unionSites Xh → R.sites X ⊆ W)
    (h𝒜 : ∀ F p, ∀ t ∈ 𝒜 F p, ∀ X ∈ Cubes.domains (C.pi j hj).num, (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj → ∀ hX : R.sites X ⊆ (C.pi m hm).unionSites Xh,
      t.1.restrict (hX.trans hY) ∈ R.domain X) {b : ℝ} (hb : IsCollectedBound C hj hD hm Xh ϱ κ b) :
    HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), r ω, h ω)) free
      (fun ω => R.collectedBoundaryInto ℓ hD hm Xh (PairOn.ofCurrent a hG ((C.pi m hm).unionSites Xh) (U ω))) b := by
  classical
  subst hD
  set s := (CubeSystem.collectedFrom C j D hm Xh).filter fun X ↦ (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj with hs
  have hsd : ∀ X ∈ s, X ∈ C.collectedFrom j D hm Xh ∧ X ∈ Cubes.domains (C.pi j hj).num ∧ (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj := fun X hX =>
    ⟨(mem_filter.1 hX).1, (mem_filter.1 (mem_filter.1 hX).1).1, (mem_filter.1 hX).2⟩
  have hbs := hb s (fun X hX => (hsd X hX).2.1) fun X hX => (hsd X hX).1
  have h1 : HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), r ω, h ω)) free
      (fun ω => ∑ X ∈ s, R.valueOn X (PairOn.ofCurrent a hG ((C.pi (j + D) hm).unionSites Xh) (U ω))) (∑ X ∈ s, ϱ * Real.exp (-κ * (C.pi j hj).linSize X)) := by
    refine HasPart.sum s fun X hX => ?_
    obtain ⟨-, k1, k2⟩ := hsd X hX
    by_cases hXh : R.sites X ⊆ (C.pi (j + D) hm).unionSites Xh
    · exact (HasPart.rTerm hR k1 (hXh.trans hY) (hW X k1 k2 hXh) fun F p t ht => h𝒜 F p t ht X k1 k2 hXh).congr (fun ω => (R.valueOn_eq hXh (PairOn.ofCurrent a hG _ (U ω))).symm) le_rfl
    · exact (HasPart.zero G W Rb A 𝒜 F p _ free).congr (fun ω => by rw [RTermFamily.valueOn, dite_eq_right hXh]) (mul_nonneg hϱ (Real.exp_pos _).le)
  have hw := ℓ.collectedWeight_mem (j + D) hm Xh
  refine (h1.smul (c := (ℓ.collectedWeight (j + D) hm Xh : ℂ)) ?_).congr (fun ω => rfl) hbs
  rw [Complex.norm_real, Real.norm_of_nonneg hw.1]
  exact hw.2

end Collected

end HasPart

end CoreLean.WilsonLoop

end
