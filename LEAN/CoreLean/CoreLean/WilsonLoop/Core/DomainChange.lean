module

public import CoreLean.WilsonLoop.Core.RegionClass
public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.WilsonLoop.Core.OldTermBound

@[expose] public section

/-!
# The pairs of the constructions under a change of the domains of the reference sequence

Core, `def:evaluation-pairs`: a pair carries its scale and its label, and the conditions on it read the lattice, the grids, and the label. They do not read the domains of the sequence over
which the pairs are formed. So the pairs over two sequences on one torus correspond to each other, with their formations and their roots.

* `PairData.changeDomains`, `Root.changeDomains`, `BaseForms.changeDomains`: the corresponding pairs, roots, and forms.
* `Formed.changeDomains`, `JoinedToReal.changeDomains`: the formations and the joined pairs correspond.
* `changeDomains_mem_stepRoots`: the roots of a step correspond.
-/

open Set Filter Topology Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

variable (R' hR' Ω' h0 h1 h2 h3 h4)

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

/-- The pair over the sequence with other domains. -/
def PairData.changeDomains (P : PairData S N) : PairData (S') N := ⟨P.j, P.Ω, P.X, P.Ub, P.J, P.U⟩

/-- The root over the sequence with other domains. -/
def Root.changeDomains (r : Root S N) : Root (S') N :=
  ⟨r.P.changeDomains R' hR' Ω' h0 h1 h2 h3 h4, r.W, r.R.changeDomains R' hR' Ω' h0 h1 h2 h3 h4, r.WR⟩

/-- The forms over the sequence with other domains. -/
def BaseForms.changeDomains (F : BaseForms N S) : BaseForms N (S') := ⟨F.A, F.K, F.ψ, F.p, F.base⟩

variable {R' hR' Ω' h0 h1 h2 h3 h4}

set_option hygiene false in
local notation "chP" => PairData.changeDomains R' hR' Ω' h0 h1 h2 h3 h4
set_option hygiene false in
local notation "chR" => Root.changeDomains R' hR' Ω' h0 h1 h2 h3 h4
set_option hygiene false in
local notation "chF" => BaseForms.changeDomains R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG S} {Q' : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root S N)} {𝓡' : Set (Root (S') N)}

theorem ExplicitConditions.changeDomains {βd CJ : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {d ρ₀ ρ₁ : ℕ → ℝ}
    {Ub U : Config N (SequenceAverages.N0 S)} {J A' p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p) : ExplicitConditions (S') G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p :=
  ExplicitConditions.of_setDomains (S := S') (R' := S.R) (hR' := S.one_le_R) (Ω' := S.Ω) (h0 := S.Ω_zero) (h1 := S.Ω_succ) (h2 := S.Ω_top) (h3 := S.cubes) (h4 := S.sep) h

theorem LayerGauges.changeDomains {Br : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {r : ℕ → ℝ} {U : Config N (SequenceAverages.N0 S)}
    (h : LayerGauges S G Br Ω j X r U) : LayerGauges (S') G Br Ω j X r U := ⟨h.box_class, h.box_top⟩

theorem PairData.IsExplicit.changeDomains (hβ : Q'.βd = Q.βd) (hB : Q'.Br = Q.Br) {s : PairSize} {P : PairData S N} (h : P.IsExplicit Q ρ s) : (chP P).IsExplicit Q' ρ s := by
  obtain ⟨hg, A', K, ψ, p, he⟩ := h
  refine ⟨?_, A', K, ψ, p, ?_⟩
  · rw [hB]; exact hg.changeDomains
  · rw [hβ]; exact he.changeDomains

theorem BaseCurrent.changeDomains (hβ : Q'.βd = Q.βd) {s : PairSize} {P : PairData S N} {W : Config N (SequenceAverages.N0 S)} (h : BaseCurrent hG Q ρ s P W) :
    BaseCurrent hG Q' ρ s (chP P) W := by
  obtain ⟨K, ψ, p, he⟩ := h
  refine ⟨K, ψ, p, ?_⟩
  rw [hβ]; exact he.changeDomains

omit [NeZero N] in
theorem IsBelow.changeDomains {P : PairData S N} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} (h : IsBelow P j Ω X) :
    IsBelow (chP P) j Ω X := ⟨h.scale, h.zero, h.anti, h.seq, h.set⟩

theorem IsMoveField.changeDomains (hβ : Q'.βd = Q.βd) {n : ℕ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {h : ℝ} {A : Form1 N (SequenceAverages.N0 S)}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q n X U h A ψ') : IsMoveField Q' n X U h A ψ' :=
  ⟨hA.form_mem, hA.fun_mem, hβ ▸ ⟨hA.form.sup, hA.form.grad, hA.form.holder⟩, hA.fun_sup, hβ ▸ hA.fun_holder⟩

theorem IsOfSize.changeDomains {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ : ℝ} {J : Form1 N (SequenceAverages.N0 S)}
    (h : IsOfSize S hG βd X U j γ J) : IsOfSize (S') hG βd X U j γ J := by
  obtain ⟨hγ, K, ψ, p, H⟩ := h
  exact ⟨hγ, K, ψ, p, { H with }⟩

theorem IsFreeField.changeDomains (hβ : Q'.βd = Q.βd) {i : ℕ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {A J : Form1 N (SequenceAverages.N0 S)}
    (h : IsFreeField Q ρ i X U A J) : IsFreeField Q' ρ i X U A J :=
  ⟨h.form_mem, h.form_sup, h.form_grad, hβ ▸ IsOfSize.changeDomains h.second⟩

theorem IsTwist.changeDomains {i j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} {Ub U : Config N (SequenceAverages.N0 S)}
    {l : Form0 N (SequenceAverages.N0 S)} (h : IsTwist (S := S) G ρ i j Ω X Ub U l) : IsTwist (S := S') G ρ i j Ω X Ub U l :=
  ⟨h.mem, fun a x hx => h.size a x ⟨hx.le, hx.mem, hx.notMem⟩, h.form_sup, h.form_grad⟩

/-- **The formations over two sequences correspond.** -/
theorem Formed.changeDomains (hβ : Q'.βd = Q.βd) (hB : Q'.Br = Q.Br) (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') {r : Root S N} {tw : Bool} {P R : PairData S N}
    (h : Formed Q ρ 𝓡 r tw P R) : Formed Q' ρ 𝓡' (chR r) tw (chP P) (chP R) := by
  induction h with
  | root hr hb => exact .root (h𝓡 _ hr) hb.changeDomains
  | moved _ he hc hj hjn hb hA ih => exact .moved ih (he.changeDomains hβ hB) (hc.changeDomains hβ) hj hjn hb.changeDomains (hA.changeDomains hβ)
  | free hr hb he hb' hf => exact .free (h𝓡 _ hr) hb.changeDomains (he.changeDomains hβ hB) hb'.changeDomains (hf.changeDomains hβ)
  | twisted _ he hc hb ht ih => exact .twisted ih (he.changeDomains hβ hB) (hc.changeDomains hβ) hb.changeDomains ht.changeDomains

theorem Formed.InSet.changeDomains (hβ : Q'.βd = Q.βd) (hB : Q'.Br = Q.Br) (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') {s : PairSize} {r : Root S N} {tw : Bool} {P R : PairData S N}
    (h : Formed.InSet Q ρ 𝓡 s r tw P R) : Formed.InSet Q' ρ 𝓡' s (chR r) tw (chP P) (chP R) :=
  ⟨h.formed.changeDomains hβ hB h𝓡, h.explicit.changeDomains hβ hB, h.base.changeDomains hβ⟩

/-- **The joined pairs over two sequences correspond**, for classes of pairs which correspond. -/
theorem JoinedToReal.changeDomains {𝔓 : Set (PairData S N × BaseForms N S)} {𝔓' : Set (PairData (S') N × BaseForms N (S'))} (h𝔓 : ∀ p ∈ 𝔓, (chP p.1, chF p.2) ∈ 𝔓')
    {p : PairData S N × BaseForms N S} (h : JoinedToReal G 𝔓 p) : JoinedToReal G 𝔓' (chP p.1, chF p.2) := by
  obtain ⟨Pz, Fz, e1, e2, hl, ha, hr, hm⟩ := h
  refine ⟨fun z => chP (Pz z), fun z => chF (Fz z), congrArg _ e1, congrArg _ e2, hl, fun y hy => ?_, hr.mono fun r h => ⟨h.1, ⟨h.2.A, h.2.K, h.2.ψ, h.2.p, h.2.base⟩⟩,
    fun y hy => h𝔓 _ (hm y hy)⟩
  obtain ⟨a1, a2, a3⟩ := ha y hy
  exact ⟨a1, a2, ⟨a3.A, a3.K, a3.ψ, a3.p, a3.base⟩⟩

/-- The form of a base over two sequences corresponds. -/
theorem IsBaseForm.changeDomains {β : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {t : ℕ → ℝ} {W U : Config N (SequenceAverages.N0 S)} {B : Form1 N (SequenceAverages.N0 S)}
    (h : IsBaseForm (S := S) G β Ω j X t W U B) : IsBaseForm (S := S') G β Ω j X t W U B :=
  ⟨h.rep, h.form_mem, fun i x hx => h.form_sup i x ⟨hx.le, hx.mem, hx.notMem⟩, fun i x hx => h.form_grad i x ⟨hx.le, hx.mem, hx.notMem⟩,
    fun i x hx => h.form_holder i x ⟨hx.le, hx.mem, hx.notMem⟩⟩

theorem mem_formedSet_changeDomains (hβ : Q'.βd = Q.βd) (hB : Q'.Br = Q.Br) (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') {s : PairSize} (p : PairData S N × BaseForms N S)
    (h : p ∈ formedSet Q ρ 𝓡 s) : (chP p.1, chF p.2) ∈ formedSet Q' ρ 𝓡' s := by
  obtain ⟨⟨r, tw, R, h, hb⟩, he⟩ := h
  refine ⟨⟨_, tw, _, h.changeDomains hβ hB h𝓡, ?_⟩, ?_⟩
  · refine ⟨?_, hb.regular.one_le, hb.regular.real, hb.regular.plaq, hb.regular.current, hb.regular.plaqIn, hb.regular.currentIn⟩
    rw [hβ]
    exact hb.form.changeDomains
  rw [hβ]; exact he.changeDomains

theorem PairData.IsJoined.changeDomains (hβ : Q'.βd = Q.βd) (hB : Q'.Br = Q.Br) (h𝓡 : ∀ r ∈ 𝓡, chR r ∈ 𝓡') {s : PairSize} {P : PairData S N}
    (h : PairData.IsJoined Q ρ 𝓡 s P) : PairData.IsJoined Q' ρ 𝓡' s (chP P) :=
  h.elim fun _ hF => ⟨_, hF.changeDomains (mem_formedSet_changeDomains hβ hB h𝓡)⟩

theorem PairData.HasRoom.changeDomains (hβ : Q'.βd = Q.βd) {n : ℕ} {b : ℝ} {Zs : Set (Tor (ellT S.L S.mT))} {P : PairData S N} (h : P.HasRoom Q ρ n b Zs) :
    (chP P).HasRoom Q' ρ n b Zs := by
  obtain ⟨A', K, ψ, p, he⟩ := h
  refine ⟨A', K, ψ, p, ?_⟩
  rw [hβ]; exact he.changeDomains

theorem IsRegularIn.changeDomains {τ : ℕ → ℝ} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {Z : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (h : IsRegularIn hG S τ j Ω Z U) : IsRegularIn hG (S') τ j Ω Z U := ⟨h.plaq, h.current⟩

theorem IsLayerRegular.changeDomains {K : ℝ} {α : ℕ → ℝ} {P : PairData S N} (h : IsLayerRegular hG S K α P) : IsLayerRegular hG (S') K α (chP P) :=
  ⟨h.one_le, h.real, h.plaq, h.current, h.plaqIn, h.currentIn⟩

/-- **The roots of a step over two sequences correspond**: the sequence of a critical configuration is one of its own. -/
theorem changeDomains_mem_stepRoots {α : ℕ → ℝ} (𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S))) (r : Root S N) (h : r ∈ stepRoots hG S α 𝔅) : chR r ∈ stepRoots hG (S') α 𝔅 := by
  obtain ⟨⟨m, Ω, X, U, he, hz, hn, H⟩, e, hW, hJ, hB⟩ := h
  exact ⟨⟨m, Ω, X, U, congrArg chR he, hz, hn, H.imp_right (Or.imp_left fun h => ⟨h.1, h.2.1, h.2.2.changeDomains⟩)⟩, congrArg chP e, hW, fun μ x hI => hJ μ x hI, hB⟩

end CoreLean.WilsonLoop
