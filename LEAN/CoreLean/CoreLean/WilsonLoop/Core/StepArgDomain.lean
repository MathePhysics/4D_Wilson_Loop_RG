module

public import CoreLean.WilsonLoop.Core.StepArgRotation
public import CoreLean.WilsonLoop.Core.StepSystems
public import CoreLean.WilsonLoop.Core.TermPairSets

@[expose] public section

/-!
# The domain of a new boundary term contains the pairs of the constructions

Core, `thm:step-density`(iii): the domain of `𝐁^{(n+1)}(X)` contains every pair of `𝔈_{n+1}(X; θρ)` which is joined to real pairs, at every rotation and every boundary
field. The parts of the term are formed on sets of arguments which have a representative with the bounds of a step; this set of arguments is `stepDat`, and the theorem is
its two properties: the joined pairs have all transforms and conjugates in it, and a family whose parts are defined on it has them in its domain.

* `stepDat`: the arguments with a representative which has the bounds of a step's argument, of its rotation, and of its boundary field, and near which the terms of the earlier
  scales are defined.
* `IsGoodAt`: the terms of the earlier scales are defined near the representatives of a joined pair.
* `mem_stepDat_of_formed`: the transforms by `G` of a formed pair lie in `stepDat`.
* `mem_domain_of_joined`: the joined pairs lie in the domain of a family with the criterion of `BoundaryFamily.exists_ofHasPart`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {i : ℕ} {Y W : Finset (Site (SequenceAverages.N0 S))}

/-- **The arguments with a representative which has the bounds of a step**: the bounds of `cor:step-argument-admissible`, a rotation in `G^c` and a boundary field in `𝔤^c`,
at the outer bonds `Bo l` the bounds `‖Ad_r^{±1}‖ ≤ B` and `‖Ad_r^{-1}h‖ < δ_l`, and near which all arguments lie in a set `𝒟`: this is the set on which the terms of the earlier
scales are defined. The second entry has values in `𝔤^c` at every bond; the representative gives this at the interior bonds only. -/
def stepDat (hG : G.LieInput) (S : SeqDom) {Y : Finset (Site (SequenceAverages.N0 S))} (W : Finset (Site (SequenceAverages.N0 S))) (Yt Ys : Set (Tor (ellT S.L S.mT)))
    (βd t n' γ₀ B : ℝ) (Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))) (δ : Fin i → ℝ) (𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)) : Set (BdArgs N (SequenceAverages.N0 S) i Y) :=
  {s | (∀ b, s.1.J b ∈ G.lieC) ∧ ∃ x : RepArgs N (SequenceAverages.N0 S) i, x.Represents G (aC S) W s ∧ IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p ∧ (∀ y, x.r y ∈ G.complexified) ∧
    (∀ l μ y, x.h l μ y ∈ G.lieC) ∧ (∀ l, ∀ e ∈ Bo l, AdBound (x.r e.2) B ∧ ‖x.field l e‖ < δ l) ∧ ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟}

/-- The second entry of arguments in the normal form which have a representative has values in `𝔤^c`: it vanishes where the representative does not give it. -/
theorem RepArgs.Represents.J_mem (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) {Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))} {x : RepArgs N (SequenceAverages.N0 S) i}
    {t : BdArgs N (SequenceAverages.N0 S) i Y} (hx : x.Represents G (aC S) W (t.normal W Rb)) (b : bondsIn Y) : (t.normal W Rb).1.J b ∈ G.lieC := by
  by_cases h : b.1 ∈ bondsIn (Y ∩ W) ∧ b.1 ∈ innerBondsIn (Y ∩ W)
  · rw [hx.eq_J b h.1 h.2]
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (WalkFamilies.Ds2_mem_lieC hG _ (fun μ y => hc (hx.U_mem μ y)) hx.K_mem _ _)
      (D0_mem_lieC hG _ (fun μ y => hc (hx.U_mem μ y)) hx.ψ_mem _ _)) (hx.p_mem _ _)
  · have e : (t.normal W Rb).1.J b = 0 := ite_eq_right h
    rw [e]
    exact (G.lieCSubmodule hG).zero_mem

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

variable {θ : ℝ} {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {Rb Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {rb : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}

/-- **The arguments near the representatives of a joined pair lie in `𝒟`**: this is asked for the pair `P` with the forms `F`, for the rotations `r` in a set `ad` and the
boundary fields `h`, for the transforms by `u` with `ur ∈ ad`, and for the representatives with the bounds of a step whose gauge field and form are the transforms of those of
`P` on its domain. `OldTerm.eventually_isRead_of_joined` gives this for the terms of the earlier scales. -/
def IsGoodAt (Q : PairSetting hG (S')) (𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)) (Y W : Finset (Site (SequenceAverages.N0 S))) (Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S)))
    (Yt Ys : Set (Tor (ellT S.L S.mT))) (t₀ ν₁ γ₀ : ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))) (rb : BoundaryRadii) (Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S)))
    (ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)) (P : PairData (S') N) (F : BaseForms N (S')) : Prop :=
  ∀ (r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin i → Form1 N (SequenceAverages.N0 S)), r ∈ ad → IsRotation G Ωb rb i Y r →
    IsBoundaryField G rb i Sb h → ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → u * r ∈ ad →
      ∀ x : RepArgs N (SequenceAverages.N0 S) i,
        x.Represents G (aC S) W ((BdArgs.gauge u ((pairRestrict Y (P.Ub, P.J), r, h) : BdArgs N (SequenceAverages.N0 S) i Y)).normal W Rb) →
          IsStepArg hG S Yt Ys Q.βd t₀ (2 * ν₁) γ₀ x.U x.A x.K x.ψ x.p → (∀ y, x.r y ∈ G.complexified) → (∀ l μ y, x.h l μ y ∈ G.lieC) →
            (∀ μ y, y ∈ bondsOf (RetainedSmallField.fineSet S P.X) μ → x.U μ y = P.U.gauge u μ y ∧ x.A μ y = Ad (u y) (F.A μ y)) →
              ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟

/-- **The transforms by `G` of a formed pair** whose gauge field is regular on the set `Yt` **lie in `stepDat`**, with every rotation and every boundary field. An outer bond which starts in the support
starts in a layer of an index at least one, whose rotation radius is at most `θ`, or outside `Ω₁` with the radius of the index one; at the other outer bonds the arguments in the normal
form are trivial. -/
theorem mem_stepDat_of_formed (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {τ : ℕ → ℝ} {s : PairSize}
    {P : PairData (S') N} {F : BaseForms N (S')} (hP : (P, F) ∈ formedSet Q ρ 𝓡 s) {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ}
    (hR : IsReadBy S ρ τ P.j P.Ω P.X Y W Yt Ys t₀ ν₁ γ₀) (hreg : IsRegularIn hG S τ P.j P.Ω Yt P.U) (hrb : rb.IsValid i) {r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {h : Fin i → Form1 N (SequenceAverages.N0 S)} (hr : IsRotation G Ωb rb i Y r) (hh : IsBoundaryField G rb i Sb h) (hRb : ∀ l, Rb l ⊆ Sb (l + 1)) (hθ : 0 ≤ θ)
    (hlay : ∀ l, ∀ e ∈ Bo l, e.2 ∈ Y → ∃ m, 1 ≤ m ∧ m ≤ i ∧ (e.2 ∈ Ωb m ∨ m = 1) ∧ e.2 ∉ Ωb (m + 1) ∧ rb.rotation m ≤ θ) {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)}
    {ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} (h𝒟 : IsGoodAt Q 𝒟 Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F) (hra : r ∈ ad)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) (hur : u * r ∈ ad) :
    (BdArgs.gauge u ((pairRestrict Y (P.Ub, P.J), r, h) : BdArgs N (SequenceAverages.N0 S) i Y)).normal W Rb ∈
      stepDat hG S W Yt Ys Q.βd t₀ (2 * ν₁) γ₀ (1 + θ) Bo (fun l => 2 * rb.field (l + 1)) 𝒟 := by
  obtain ⟨t, ht⟩ : ∃ t : BdArgs N (SequenceAverages.N0 S) i Y, t = (pairRestrict Y (P.Ub, P.J), r, h) := ⟨_, rfl⟩
  obtain ⟨x, hx, hx', hxU⟩ := exists_represents_of_formed (Rb := Rb) hc hρ hP hR hreg (t := t) (by rw [ht]) hu
  have hr' : IsRotation G Ωb rb i Y (t.gauge u).2.1 := by rw [ht]; exact hr.gauge hc hu
  have hh' : IsBoundaryField G rb i Sb (t.gauge u).2.2 := by rw [ht]; exact hh.gauge hG hc hu
  have e1 := hx.r_mem hr'
  have e2 := hx.h_mem hG hh' hRb
  rw [← ht]
  refine ⟨hx.J_mem hG hc, x, hx, hx', e1, e2, fun l e he => ?_, h𝒟 r h hra hr hh u hu hur x (by rw [← ht]; exact hx) hx' e1 e2 hxU⟩
  by_cases hY : e.2 ∈ Y
  · obtain ⟨m, m1, m2, m3, m4, m5⟩ := hlay l e he hY
    have hb := hx.r_bound hrb hr' hY m1 m2 m3 m4
    exact ⟨hb.mono (add_le_add_right m5 1), hx.field_lt hrb hh' hRb (hb.mono (by linarith only [(hrb.rotation_mem m m1 m2).2]))⟩
  · have h1 : x.r e.2 = 1 := (congrFun hx.eq_r e.2).trans (ite_eq_right hY)
    exact ⟨h1 ▸ adBound_one (by linarith only [hθ]), hx.field_lt hrb hh' hRb (h1 ▸ adBound_one one_le_two)⟩

variable {π : CubeGrid (SequenceAverages.N0 S)} {geo : BoundaryGeometry π} {w k : ℕ} {Par : Type*} {B : BoundaryFamily N π i Par}
  {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {X : Finset π.Idx}

/-- **`thm:step-density`(iii), the domain**: a family of boundary terms with the criterion `hB` of `BoundaryFamily.exists_ofHasPart`, whose parts are defined on `stepDat`, has
in its domain the joined pairs with every admissible rotation and every boundary field, if the gauge field of the pair
is regular on the set `Yt` (`hreg`) and the arguments near the representatives of the joined pairs with the same label and the same gauge field lie in the set `𝒟` (`h𝒟`). The parts can also ask that the pair lies in a set `𝒬` of the kind `TermPairSet` which contains the joined pairs with this label: the pairs at which
the subtracted and the collected `𝐑`-terms are defined. The conjugate of a joined pair is joined, and the set of the admissible rotations is closed under the conjugation (`hadc`). -/
theorem mem_domain_of_joined (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {τ : ℕ → ℝ} {s : PairSize}
    {P : PairData (S') N} (hP : PairData.IsJoined Q ρ 𝓡 s P) {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ} (hY : B.support X = geo.support w k X)
    (hR : IsReadBy S ρ τ P.j P.Ω P.X (B.support X) W Yt Ys t₀ ν₁ γ₀) (hreg : IsRegularIn hG S τ P.j P.Ω Yt P.U) (hrb : rb.IsValid i)
    (hreach : ∀ A ∈ geo.fieldReach w k X, A ⊆ geo.support w k X) (hθ : 0 ≤ θ)
    (hlay : ∀ l, ∀ e ∈ Bo l, e.2 ∈ B.support X → ∃ m, 1 ≤ m ∧ m ≤ i ∧ (e.2 ∈ Ωb m ∨ m = 1) ∧ e.2 ∉ Ωb (m + 1) ∧ rb.rotation m ≤ θ)
    {F : ScaleForms N (SequenceAverages.N0 S)} (hF : ∀ l μ x, F l μ x ∈ G.lie) {p : Par}
    {𝒜 : ScaleForms N (SequenceAverages.N0 S) → Par → Set (BdArgs N (SequenceAverages.N0 S) i (B.support X))}
    (hB : ∀ F p (t : BdArgs N (SequenceAverages.N0 S) i (B.support X)), t.2.1 ∈ adm X → IsRotation G Ωb rb i (B.support X) t.2.1 →
      IsBoundaryField G rb i (geo.boundaryBondsIn Sb (B.support X)) t.2.2 →
      (∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X →
        (t.gauge u).normal W (BoundaryFamily.readBonds geo Sb w k X) ∈ 𝒜 (cutForms i F) p) →
      (∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X →
        (t.conj.gauge u).normal W (BoundaryFamily.readBonds geo Sb w k X) ∈ 𝒜 (cutForms i (conjForms F)) p) → t ∈ B.domain X F p)
    {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)} {𝒬 : Set (PairOn N (B.support X))} (h𝒬 : TermPairSet G W 𝒬)
    (h𝒬P : ∀ (P' : PairData (S') N) (F' : BaseForms N (S')), JoinedToReal G (formedSet Q ρ 𝓡 s) (P', F') → P'.j = P.j → P'.Ω = P.Ω → P'.X = P.X → P'.U = P.U →
      pairRestrict (B.support X) (P'.Ub, P'.J) ∈ 𝒬)
    (h𝒜 : ∀ a ∈ stepDat hG S W Yt Ys Q.βd t₀ (2 * ν₁) γ₀ (1 + θ) Bo (fun l => 2 * rb.field (l + 1)) 𝒟, a.1 ∈ 𝒬 → a ∈ 𝒜 (cutForms i F) p)
    (h𝒟 : ∀ (P' : PairData (S') N) (F' : BaseForms N (S')), JoinedToReal G (formedSet Q ρ 𝓡 s) (P', F') → P'.j = P.j → P'.Ω = P.Ω → P'.X = P.X → P'.U = P.U →
      IsGoodAt Q 𝒟 (B.support X) W (BoundaryFamily.readBonds geo Sb w k X) Yt Ys t₀ ν₁ γ₀ Ωb rb (geo.boundaryBondsIn Sb (B.support X)) (adm X) P' F')
    (hadc : ∀ r ∈ adm X, (fun y => conjU (r y)) ∈ adm X)
    {r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Fin i → Form1 N (SequenceAverages.N0 S)} (hra : r ∈ adm X)
    (hr : IsRotation G Ωb rb i (B.support X) r) (hh : IsBoundaryField G rb i (geo.boundaryBondsIn Sb (B.support X)) h) :
    (pairRestrict (B.support X) (P.Ub, P.J), r, h) ∈ B.domain X F p := by
  have hRb : ∀ l : Fin i, BoundaryFamily.readBonds geo Sb w k X l ⊆ geo.boundaryBondsIn Sb (B.support X) (l + 1) := fun l e he => by
    obtain ⟨A, hA, heA⟩ := mem_iUnion₂.1 he
    rw [hY]
    exact geo.boundaryBondsIn_mono Sb (hreach A hA) _ heA
  obtain ⟨F₁, hF₁⟩ := hP
  refine hB F p _ hra hr hh (fun u hu hur => h𝒜 _ ?_ (h𝒬.normal_gauge_mem (h𝒬P P F₁ hF₁ rfl rfl rfl rfl) hu)) fun u hu hur => ?_
  · exact mem_stepDat_of_formed hc hρ hF₁.mem hR hreg hrb hr hh hRb hθ hlay (h𝒟 P F₁ hF₁ rfl rfl rfl rfl) hra hu hur
  · rw [conjForms_of_mem_lie hF]
    obtain ⟨⟨P', F'⟩, h', e1, e2, e3, e4, e5, e6⟩ := hF₁.conj
    -- the conjugate of the transform is the transform of the conjugate
    have hur' : (u * fun y => conjU (r y)) ∈ adm X := by
      have e : (fun y => conjU ((u * r) y)) = u * fun y => conjU (r y) := funext fun y => by
        change conjU (u y * r y) = u y * conjU (r y)
        rw [conjU_mul, conjU_of_unitary (G.unitary _ (hu y))]
      rw [← e]
      exact hadc _ hur
    have h6 := mem_stepDat_of_formed (r := fun y => conjU (r y)) (h := fun l μ y => (h l μ y)ᴴ) hc hρ h'.mem (e1 ▸ e2 ▸ e3 ▸ hR) (e1 ▸ e2 ▸ e6 ▸ hreg) hrb hr.conj hh.conj hRb hθ hlay
      (h𝒟 P' F' h' e1 e2 e3 e6) (hadc r hra) hu hur'
    have h7 := h𝒬.normal_gauge_mem (Rb := BoundaryFamily.readBonds geo Sb w k X) (t := (pairRestrict (B.support X) (P'.Ub, P'.J), fun y => conjU (r y), fun l μ y => (h l μ y)ᴴ))
      (h𝒬P P' F' h' e1 e2 e3 e6) hu
    rw [e4, e5] at h6 h7
    exact h𝒜 _ h6 h7

end CoreLean.WilsonLoop

end
