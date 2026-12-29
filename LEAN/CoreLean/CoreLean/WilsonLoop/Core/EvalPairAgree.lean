module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.LAFieldConfig

/-!
# The conditions of the evaluation pairs read the pair on its domain

Upstream's data of the evaluation pairs (`PairData`, Core `def:evaluation-pairs`,
`Continuum Limit Drafts/BALABAN_CORE.tex`) carry their configurations and second entry on the whole
fine lattice, but the explicit conditions (E1)–(E4) on a set `X` read them on `X` only: the pair
and the gauge field on the bonds of `X`, the second entry on the interior bonds of `X`, and the
transports of the gauge field along the shortest paths of the pairs of sites whose box lies in `X`,
which run in that box (upstream's `RetainedSmallField.hol_of_pairBox`).  Only the memberships
`U ∈ G`, `𝐔 ∈ G^c` are asked on the whole lattice.  The same holds for the moved pair
(`eq:moved-pair`) over a pair, on the set of the move.

This is what is needed to compare upstream's moves, which move the whole datum, with ours, which
move the restriction of a pair to `X` continued by `1` off `X`.

## Main definitions

* `CoreLean.WilsonLoop.EqOnBondsOf`: two fields agree on the bonds of a set of sites, the `Set`
  form of `EqOnBondsIn`.
* `CoreLean.WilsonLoop.PairData.AgreeOn`: two data whose configurations and gauge fields agree on
  the bonds of `X` and whose second entries agree on the interior bonds of `X`.
* `CoreLean.WilsonLoop.PairData.Agree`: two data with the same scale, label and set, which agree on
  their set; an equivalence (`PairData.Agree.equivalence`).

## Main statements

* `CoreLean.WilsonLoop.ExplicitConditions.congr`, `CoreLean.WilsonLoop.LayerGauges.congr`: the
  explicit conditions and (E2) read the data on `X`.
* `CoreLean.WilsonLoop.PairData.IsExplicit.congr`: upstream's explicit conditions pass to an
  agreeing datum with the memberships on the whole lattice.
* `CoreLean.WilsonLoop.PairData.AgreeOn.move`, `CoreLean.WilsonLoop.PairData.Agree.move`: the moved
  pair over a datum reads the datum on the set of the move.
* `CoreLean.WilsonLoop.IsMoveField.congr_config`: the fields of a move read the gauge field on the
  bonds of the set of the move.

## References

* Core `def:evaluation-pairs`, `eq:moved-pair`, `eq:holder`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField PairConcrete LatticePaths
  Transports Blocks WilsonLoop

/-! ### Agreement on the bonds of a set of sites -/

namespace WilsonLoop

variable {n : ℕ} {α : Type*}

/-- **Two fields agree on the bonds of a set `W` of sites**: at the bonds `(ν, y)` with both ends
in `W` (`bondsOf W ν`).  The `Set` form of `EqOnBondsIn`, stated for functions
`Fin 4 → Site n → α`, so for configurations, forms and gauge fields alike. -/
def EqOnBondsOf (W : Set (Site n)) (U U' : Fin 4 → Site n → α) : Prop :=
  ∀ ν, ∀ y ∈ bondsOf W ν, U ν y = U' ν y

namespace EqOnBondsOf

variable {W W' : Set (Site n)} {U U' U'' : Fin 4 → Site n → α}

@[refl]
theorem refl (W : Set (Site n)) (U : Fin 4 → Site n → α) : EqOnBondsOf W U U :=
  fun _ _ _ ↦ rfl

@[symm]
theorem symm (h : EqOnBondsOf W U U') : EqOnBondsOf W U' U := fun ν y hy ↦ (h ν y hy).symm

theorem trans (h : EqOnBondsOf W U U') (h' : EqOnBondsOf W U' U'') : EqOnBondsOf W U U'' :=
  fun ν y hy ↦ (h ν y hy).trans (h' ν y hy)

/-- Agreement on the bonds of `W` gives agreement on the bonds of every smaller set. -/
theorem mono (h : EqOnBondsOf W U U') (hW : W' ⊆ W) : EqOnBondsOf W' U U' :=
  fun ν y hy ↦ h ν y ⟨hW hy.1, hW hy.2⟩

end EqOnBondsOf

/-- Agreement on the bonds of a finite set of sites is agreement on the bonds of the set. -/
theorem eqOnBondsIn_iff_eqOnBondsOf [NeZero n] {X : Finset (Site n)} {U U' : Fin 4 → Site n → α} :
    EqOnBondsIn X U U' ↔ EqOnBondsOf (X : Set (Site n)) U U' :=
  ⟨fun h ν y hy ↦ h (ν, y) (mem_bondsIn.2 hy), fun h b hb ↦ h b.1 b.2 (mem_bondsIn.1 hb)⟩

/-- The plaquette `p_{μν}(x)` of a configuration, for a plaquette of `W`, reads it on the bonds of
`W`; the `Set` form of `plaq_congr_of_bondsIn`. -/
theorem plaq_congr_of_plaqIn [NeZero n] {W : Set (Site n)} {U U' : Config N n}
    (hU : EqOnBondsOf W U U') {μ ν : Fin 4} {x : Site n} (hx : PlaqIn W μ ν x) :
    plaq U μ ν x = plaq U' μ ν x := by
  obtain ⟨h0, hμ, hν, hμν⟩ := hx
  have e : x + unit _ ν + unit _ μ = x + unit _ μ + unit _ ν := by abel
  rw [plaq_eq, plaq_eq, hU μ x ⟨h0, hμ⟩, hU ν _ ⟨hμ, hμν⟩, hU μ _ ⟨hν, by rw [e]; exact hμν⟩,
    hU ν x ⟨h0, hν⟩]

end WilsonLoop

/-! ### The Hölder numbers read the data at the pairs counted -/

namespace RetainedSmallField

/-- **The terms of a restricted Hölder number read the data at the pairs counted**: two
configurations with the same transports along the shortest paths of the pairs counted, and
components with the same values at their ends, give the same terms. -/
theorem holderTermsOn_congr {n : ℕ} [NeZero n] {ι : Type*} {L j : ℕ} {U U' : Config N n} {β : ℝ}
    {f f' : ι → Site n → Matrix (Fin N) (Fin N) ℂ} {P : ι → Site n → Site n → Prop}
    (h : ∀ i x x' γ, P i x x' → d1 x x' ≤ L ^ j → IsShortest x x' γ →
      U.hol γ = U'.hol γ ∧ f i x = f' i x ∧ f i x' = f' i x') :
    holderTermsOn L j U β f P = holderTermsOn L j U' β f' P := by
  ext t
  constructor <;> rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩ <;>
    obtain ⟨e1, e2, e3⟩ := h i x x' γ hP hd hγ <;>
    exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2, e3]⟩

end RetainedSmallField

namespace WilsonLoop

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-! ### The explicit conditions read the data on the domain -/

/-- **The explicit conditions read the data on `X`** (Core `def:evaluation-pairs`): the
conditions (E1), (E3), (E4) of a pair pass to a pair whose configuration and gauge field agree with
it on the bonds of `X` and whose second entry agrees with it on the interior bonds of `X`, if the
new gauge field has its values in `G` and the new configuration in `G^c` on the whole lattice, for
`4 L^j < N₀`. -/
theorem ExplicitConditions.congr [NeZero N] {G : GaugeGroup N} {βd : ℝ} {Ω : ℕ → Set Torus}
    {j : ℕ} {X : Set Torus} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {Ub Ub' : Cfg} {J J' : Forms} {U U' : Cfg}
    {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Forms} (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p)
    (hN : 4 * S.L ^ j < SequenceAverages.N0 S) (hUb : EqOnBondsOf (fineSet S X) Ub Ub')
    (hJ : ∀ ν y, IsInteriorBond S (fineSet S X) ν y → J ν y = J' ν y)
    (hU : EqOnBondsOf (fineSet S X) U U') (hreal : ∀ μ x, U' μ x ∈ G.carrier)
    (hpair : ∀ μ x, Ub' μ x ∈ G.complexified) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub' J' U' A' K ψ p := by
  have hn {i : ℕ} (hi : i ≤ j) {x x' : Fine} (hd : d1 x x' ≤ S.L ^ i) :
      4 * d1 x x' < SequenceAverages.N0 S :=
    (Nat.mul_le_mul_left 4 (hd.trans (Nat.pow_le_pow_right S.Lpos hi))).trans_lt hN
  exact
    { rep := fun μ x hx ↦ by rw [← hUb μ x hx, ← hU μ x hx]; exact h.rep μ x hx
      real_mem := hreal
      pair_mem := hpair
      form_mem := h.form_mem
      plaq_real := fun i x hi μ ν hμν hp ↦ by
        rw [← plaq_congr_of_plaqIn hU hp]; exact h.plaq_real i x hi μ ν hμν hp
      plaq_pair := fun i x hi μ ν hμν hp ↦ by
        rw [← plaq_congr_of_plaqIn hUb hp]; exact h.plaq_pair i x hi μ ν hμν hp
      form_sup := h.form_sup
      form_grad := fun i x hi μ ν hp ↦ by
        have e : gradU (aC S) U A' (μ, ν) x = gradU (aC S) U' A' (μ, ν) x := by
          simp only [gradU, Dfw, hU μ x ⟨hp.1, hp.2.1⟩]
        rw [← e]; exact h.form_grad i x hi μ ν hp
      K_mem := h.K_mem
      ψ_mem := h.ψ_mem
      p_mem := h.p_mem
      K_skew := h.K_skew
      second := fun μ x hx ↦ by
        obtain ⟨eK, eψ⟩ := Ds2_D0_interior S hU hx K ψ
        rw [← hJ μ x hx, ← eK, ← eψ]
        exact h.second μ x hx
      K_sup := h.K_sup
      K_holder := fun i x hi μ ν x' γ hμν hB hne hd hγ ↦ by
        rw [← hol_of_pairBox S _ (by simp [squareOffsets]) hγ (hn hi.le hd) hB hU]
        exact h.K_holder i x hi μ ν x' γ hμν hB hne hd hγ
      ψ_sup := h.ψ_sup
      ψ_holder := fun i x hi x' γ hB hne hd hγ ↦ by
        rw [← hol_of_pairBox S _ (by simp [siteOffsets]) hγ (hn hi.le hd) hB hU]
        exact h.ψ_holder i x hi x' γ hB hne hd hγ
      p_sup := h.p_sup }

/-- **(E2) reads the gauge field on the bonds of `X`** (Core `def:pair-space-layers`(ii)): the
gauges on the cubes read it on the bonds of `X` in the cubes. -/
theorem LayerGauges.congr {G : GaugeGroup N} {Br : ℝ} {Ω : ℕ → Set Torus} {j : ℕ} {X : Set Torus}
    {r : ℕ → ℝ} {U U' : Cfg} (h : LayerGauges S G Br Ω j X r U)
    (hU : EqOnBondsOf (fineSet S X) U U') : LayerGauges S G Br Ω j X r U' := by
  have hD : ∀ (B : CoverBox) μ z, z ∈ {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X} →
      z + Pi.single μ 1 ∈ {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X} →
      U μ (ofs 0 z) = U' μ (ofs 0 z) := fun B μ z hz hz' ↦
    hU μ _ ⟨hz.2, by rw [← ofs_add_single_one]; exact hz'.2⟩
  exact ⟨fun i hi B hB ↦ (h.box_class i hi B hB).congr (hD B),
    fun B hB hΩ ↦ (h.box_top B hB hΩ).congr (hD B)⟩

/-! ### The sizes of the fields of a move read the gauge field on the domain -/

/-- `‖ψ‖^{(j)}_{β,X}` reads the configuration on the bonds of `X`, for `4 L^j < N₀`. -/
theorem holder0On_congr_config {X : Set Torus} {j : ℕ} {U U' : Cfg} {β : ℝ}
    (ψ : Form0 N (SequenceAverages.N0 S)) (hN : 4 * S.L ^ j < SequenceAverages.N0 S)
    (hU : EqOnBondsOf (fineSet S X) U U') :
    holder0On S X j U β ψ = holder0On S X j U' β ψ := by
  unfold holder0On holderNormOn
  rw [holderTermsOn_congr fun _ x x' γ hB hd hγ ↦ ⟨hol_of_pairBox S _ (by simp [siteOffsets]) hγ
    ((Nat.mul_le_mul_left 4 hd).trans_lt hN) hB hU, rfl, rfl⟩]

/-- **The fields of a move read the gauge field on the bonds of `X`** (Core `eq:shift-domain`),
for `4 (L^n + 2) < N₀` (`FieldBounds.congr_config`). -/
theorem IsMoveField.congr_config [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {Q : PairSetting hG S} {n : ℕ} {X : Set Torus} {U U' : Cfg} {h : ℝ} {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hm : IsMoveField Q n X U h A ψ')
    (hN : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S) (hU : EqOnBondsOf (fineSet S X) U U') :
    IsMoveField Q n X U' h A ψ' :=
  ⟨hm.form_mem, hm.fun_mem, hm.form.congr_config hN hU, hm.fun_sup,
    holder0On_congr_config (j := n) ψ' (by omega) hU ▸ hm.fun_holder⟩

/-- The fields of a move of a size are fields of a move of every larger size. -/
theorem IsMoveField.mono [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S}
    {n : ℕ} {X : Set Torus} {U : Cfg} {h h' : ℝ} {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)}
    (hm : IsMoveField Q n X U h A ψ') (hh : h ≤ h') : IsMoveField Q n X U h' A ψ' :=
  ⟨hm.form_mem, hm.fun_mem, ⟨hm.form.sup.trans hh, hm.form.grad.trans hh, hm.form.holder.trans hh⟩,
    hm.fun_sup.trans hh, hm.fun_holder.trans hh⟩

/-! ### Agreeing data -/

/-- **Two data which agree on the bonds of `X`** (Core `def:evaluation-pairs`): their
configurations and gauge fields agree on the bonds of `X`, and their second entries on the interior
bonds of `X`.  The explicit conditions on `X` read the data only there
(`ExplicitConditions.congr`), up to the memberships on the whole lattice. -/
structure PairData.AgreeOn (X : Set Torus) (P P' : PairData S N) : Prop where
  /-- The configurations `𝐔` agree on the bonds of `X`. -/
  Ub : EqOnBondsOf (fineSet S X) P.Ub P'.Ub
  /-- The second entries `𝐉` agree on the interior bonds of `X`. -/
  J : ∀ ν y, IsInteriorBond S (fineSet S X) ν y → P.J ν y = P'.J ν y
  /-- The gauge fields `U` agree on the bonds of `X`. -/
  U : EqOnBondsOf (fineSet S X) P.U P'.U

namespace PairData.AgreeOn

variable {P P' P'' : PairData S N}

@[refl]
theorem refl (X : Set Torus) (P : PairData S N) : P.AgreeOn X P :=
  ⟨.refl _ _, fun _ _ _ ↦ rfl, .refl _ _⟩

@[symm]
theorem symm {X : Set Torus} (h : P.AgreeOn X P') : P'.AgreeOn X P :=
  ⟨h.Ub.symm, fun ν y hy ↦ (h.J ν y hy).symm, h.U.symm⟩

theorem trans {X : Set Torus} (h : P.AgreeOn X P') (h' : P'.AgreeOn X P'') : P.AgreeOn X P'' :=
  ⟨h.Ub.trans h'.Ub, fun ν y hy ↦ (h.J ν y hy).trans (h'.J ν y hy), h.U.trans h'.U⟩

/-- Agreement on the bonds of `X` gives agreement on the bonds of every smaller set. -/
theorem mono {X X' : Set Torus} (h : P.AgreeOn X P') (hX : X' ⊆ X) : P.AgreeOn X' P' :=
  ⟨h.Ub.mono (preimage_mono hX),
    fun ν y hy ↦ h.J ν y (WalkFamilies.isInteriorBond_mono (preimage_mono hX) hy),
    h.U.mono (preimage_mono hX)⟩

end PairData.AgreeOn

/-- **Two data which agree on their set** (Core `def:evaluation-pairs`): the same scale, label and
set `X`, and agreement on the bonds of `X` (`PairData.AgreeOn`).  The explicit conditions read the
data only there (`PairData.IsExplicit.congr`), up to the memberships on the whole lattice. -/
structure PairData.Agree (P P' : PairData S N) : Prop where
  /-- The same scale. -/
  j_eq : P.j = P'.j
  /-- The same label. -/
  Ω_eq : P.Ω = P'.Ω
  /-- The same set. -/
  X_eq : P.X = P'.X
  /-- The data agree on the bonds of their set. -/
  agreeOn : P.AgreeOn P.X P'

namespace PairData.Agree

variable {P P' P'' : PairData S N}

@[refl]
theorem refl (P : PairData S N) : P.Agree P :=
  ⟨rfl, rfl, rfl, .refl _ _⟩

@[symm]
theorem symm (h : P.Agree P') : P'.Agree P :=
  ⟨h.j_eq.symm, h.Ω_eq.symm, h.X_eq.symm, h.X_eq ▸ h.agreeOn.symm⟩

@[trans]
theorem trans (h : P.Agree P') (h' : P'.Agree P'') : P.Agree P'' :=
  ⟨h.j_eq.trans h'.j_eq, h.Ω_eq.trans h'.Ω_eq, h.X_eq.trans h'.X_eq,
    h.agreeOn.trans (h.X_eq ▸ h'.agreeOn)⟩

/-- Agreement of data is an equivalence relation. -/
theorem equivalence : Equivalence (PairData.Agree (S := S) (N := N)) :=
  ⟨refl, symm, trans⟩

end PairData.Agree

/-- **Upstream's explicit conditions read the datum on its set** (Core `def:evaluation-pairs`):
they pass to an agreeing datum whose gauge field has its values in `G` and whose configuration has
its values in `G^c` on the whole lattice, for `4 L^j < N₀`. -/
theorem PairData.IsExplicit.congr [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {Q : PairSetting hG S} {ρ : StepRadii} {s : PairSize} {P P' : PairData S N}
    (h : P.IsExplicit Q ρ s) (hPP' : P.Agree P') (hN : 4 * S.L ^ P.j < SequenceAverages.N0 S)
    (hreal : ∀ μ x, P'.U μ x ∈ G.carrier) (hpair : ∀ μ x, P'.Ub μ x ∈ G.complexified) :
    P'.IsExplicit Q ρ s := by
  obtain ⟨P, Ω, X, Ub, J, U⟩ := P
  obtain ⟨j', Ω', X', Ub', J', U'⟩ := P'
  obtain ⟨rfl, rfl, rfl, hUb, hJ, hU⟩ := hPP'
  obtain ⟨hE2, A', K, ψ, p, hE⟩ := h
  exact ⟨hE2.congr hU, A', K, ψ, p, hE.congr hN hUb hJ hU hreal hpair⟩

/-- **The moved pair over a datum reads the datum on the set of the move** (Core
`eq:moved-pair`): two data which agree on the bonds of `X` have agreeing moves on `X` (the current
at an interior bond reads the configuration on the bonds of `X`). -/
theorem PairData.AgreeOn.move [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {X : Set Torus}
    {P P' : PairData S N} (h : P.AgreeOn X P') (j : ℕ) (Ω : ℕ → Set Torus) (A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (P.move hG j Ω X A ψ').Agree (P'.move hG j Ω X A ψ') := by
  have hmove : EqOnBondsOf (fineSet S X) (expMul (aC S) A P.Ub) (expMul (aC S) A P'.Ub) :=
    fun ν y hy ↦ by simp only [expMul, h.Ub ν y hy]
  refine ⟨rfl, rfl, rfl, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_, h.U⟩
  · simp only [PairData.move, MovedPlaquette.move, h.Ub ν y hy]
  · simp only [PairData.move]
    rw [movedSecond_eq, movedSecond_eq, h.J ν y hy, current_congr_interior hG hmove hy,
      current_congr_interior hG h.Ub hy]
    simp only [D0, Dfw, h.Ub ν y hy.1]

/-- **The moves of two agreeing data agree** (Core `eq:moved-pair`), on every set `X` of the set
of the data (`PairData.AgreeOn.move`). -/
theorem PairData.Agree.move [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {P P' : PairData S N}
    (h : P.Agree P') (j : ℕ) (Ω : ℕ → Set Torus) {X : Set Torus} (hX : X ⊆ P.X) (A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (P.move hG j Ω X A ψ').Agree (P'.move hG j Ω X A ψ') :=
  (h.agreeOn.mono hX).move hG j Ω A ψ'

end WilsonLoop

end CoreLean
