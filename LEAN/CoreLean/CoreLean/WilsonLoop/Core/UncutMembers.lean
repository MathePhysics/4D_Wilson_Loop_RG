module

public import CoreLean.WilsonLoop.Core.ArgLayerPair
public import CoreLean.WilsonLoop.Core.SplitUncut
public import CoreLean.WilsonLoop.Core.StepSplitSets

@[expose] public section

/-!
# The sets of the potentials of the uncut walks near a representative

Core, `lem:component-weight`(iv) and the proof of `thm:step-density`: the potential of a domain `Y` reads the gauge field on the supports `W(ι)` of the walks in `Y` which stay in
the neighbourhood of a component. At an argument with the bounds of a step these supports lie in the set on which the bounds hold, so that the data of the argument, and those with
the fields `φ + sδ`, are in the set on which the potential is defined.

* `DomainSeq.restrict_mem_regularFields`: a gauge field with the bounds of a step's argument on a set which contains `W` is regular on `W`.
* `IsStepArg.pairForms`: the forms of such an argument have their numbers on `W`.
* `WalkFamilies.ActStep.IsUncutPair`, `.uncutDom`: the condition on the pair and the set of the potential of `Y`; it is the set of `MinimiserConstants.exists_isSplitPotential_uncut` for the neighbourhoods `Y_c ∩ Y`.
* `WalkFamilies.ActStep.exists_mem_walkSupport_of_mem_uncutSet`: the points read by the uncut walks of `Y` lie in the supports of these walks.
* `StepRep.eventually_uncutDom`: the splittings near a representative lie in it, for all the fields `φ + sδ`, `|s| < ϱ`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkFamilies
  PairConcrete GridMaps WilsonLoop WilsonLoop.CubeGrid WilsonLoop.DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The bounds of a gauge field on a set of the torus give its regularity on the supports in this set.** -/
theorem WilsonLoop.DomainSeq.restrict_mem_regularFields {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    {W : Finset (Site S.size)} {F : GField G S.size} {Z : Set (Site (SequenceAverages.N0 D.toSeqDom))} {α : ℝ}
    (h : WalkLocal.RetainedBaseFieldBounds (S := D.toSeqDom) hG Z (F.toConfig.cast D.size_eq_N0) α) (hW : ∀ x ∈ W, x.cast D.size_eq_N0 ∈ Z) :
    SupportField.restrict W F ∈ regularFields D W hG α := by
  have hWZ : Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ⊆ Z := by
    rintro _ ⟨x, hx, rfl⟩
    exact hW x hx
  refine ⟨fun j hj p hp => ?_, fun j hj b hb hbj => ?_⟩
  · have h2 : p ∈ plaquettesIn W := plaquettesIn_mono Finset.inter_subset_left hp
    rw [SupportField.plaqDev_extend_congr 1 F _ h2, SupportField.extend_restrict]
    obtain ⟨x, μ, ν⟩ := p
    have h3 := (h j hj).1
    have h4 : BlockHolonomies.PlaqBoundHS (F.toConfig.cast D.size_eq_N0) (Site.cast D.size_eq_N0 '' ((W ∩ D.Ω j : Finset (Site S.size)) : Set (Site S.size)))
        (α * (SequenceAverages.a0 D.toSeqDom / Lattices.sp D.toSeqDom.L D.toSeqDom.k j) ^ 2) := fun μ ν y hy =>
      h3 μ ν y (plaqIn_mono' (by rw [← D.image_cast_inter_toDomSeq_Ω]; exact Set.inter_subset_inter_left _ hWZ) hy)
    rw [BlockHolonomies.plaqBoundHS_cast_iff, D.a0_toSeqDom, D.sp_toSeqDom] at h4
    exact h4 μ ν x (plaqIn_coe_iff.2 (mem_plaquettesIn.1 hp).2)
  · rw [SupportField.current_extend_congr _ hG 1 F _ hb, SupportField.extend_restrict]
    obtain ⟨μ, x⟩ := b
    obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 hbj
    obtain ⟨hxW, hxμW⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn W hb)
    have hin : ∀ {y : Site S.size}, y ∈ W → y ∈ D.Ω j → y.cast D.size_eq_N0 ∈ Z ∩ D.toSeqDom.toDomSeq.Ω j := fun {y} h1 h2 => by
      have h3 : y.cast D.size_eq_N0 ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω j := by
        rw [D.image_cast_inter_toDomSeq_Ω]
        exact ⟨y, Finset.mem_coe.2 (Finset.mem_inter.2 ⟨h1, h2⟩), rfl⟩
      exact ⟨hWZ h3.1, h3.2⟩
    have h6 : SupportCont.Six (LatticePaths.PlaqIn (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))) μ (x.cast D.size_eq_N0) :=
      (SupportCont.six_plaqIn_image_cast _).2 (six_plaqIn_coe_iff.2 hb)
    have h5 := (h j hj).2 μ (x.cast D.size_eq_N0) (hin hxW hx) (by rw [← Site.cast_add_unit]; exact hin hxμW hxμ)
      fun ν hν => ⟨plaqIn_mono' hWZ (h6 ν hν).1, plaqIn_mono' hWZ (h6 ν hν).2⟩
    rwa [current_cast, D.a0_toSeqDom, D.sp_toSeqDom] at h5

/-- **The forms of an argument with the bounds of a step** have their numbers on the supports in the set `Y_s` of the bounds, if the plaquettes at the sites of the supports lie in
this set. -/
theorem WilsonLoop.IsStepArg.pairForms {S : WilsonLoop.Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {j : ℕ}
    {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {βd t n' γ₀ : ℝ} {x : RepArgs N (SequenceAverages.N0 D.toSeqDom) j}
    (h : IsStepArg hG D.toSeqDom Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p) (hl : x.LieForms G) (hb : x.IsBase G) (hβ : 0 ≤ βd) {𝒲 : Set (Finset (Site S.size))}
    (hW : ∀ W ∈ 𝒲, S.toTorus W ⊆ Ys ∧ ∀ z ∈ W, ∀ μ ν, LatticePaths.PlaqIn (RetainedSmallField.fineSet D.toSeqDom Ys) μ ν (z.cast D.size_eq_N0)) : D.PairForms G x.U βd n' γ₀ 𝒲 x.A x.K x.ψ x.p where
  memA := hl.1
  memK := hb.K_mem
  memψ := hb.ψ_mem
  memp := hl.2
  skew := hb.skew
  vector := by
    rintro W hW' _ ⟨z, hz, rfl⟩
    have k := h.vector _ ((hW W hW').2 z hz 0 0).1
    have ha := pow_pos (vectorBlockSpacing_pos D.toSeqDom (z.cast D.size_eq_N0)) 2
    rw [← le_sub_iff_add_le', ← le_div_iff₀' ha]
    exact (pi_norm_le_iff_of_nonneg (div_nonneg (sub_nonneg.2 k.1) ha.le)).2 fun q => (le_div_iff₀' ha).2 (le_sub_iff_add_le'.2 (k.2 q.1 q.2 ((hW W hW').2 z hz q.1 q.2)))
  second W hW' := LocalSizeAt.mono (S := D.toSeqDom) (hW W hW').1 hβ h.second

namespace WalkFamilies.ActStep

variable [CompactSpace G.carrier] {S : WilsonLoop.Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {rM : ℝ} {f : ActNums} {n : ℕ}
  {hn : n + 1 ≤ D.toSeqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD) (hg : e + n ≤ S.mT + S.k)
  (Sb : Set (Bd D.toSeqDom n)) {κc : Type*} (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom)))

/-- The supports `W(ι)` of the walks in `Y` which stay in the neighbourhood of a component. -/
def uncutSupports (Y : Finset A.cubes.Idx) : Set (Finset (Site S.size)) :=
  {W | ∃ ι X, (A.outerω Sb ι).X ⊆ Yc X ∩ cubeSet A.cubes Y ∧ W = D.walkSupport hg (A.outerω Sb ι).X}

/-- **The condition on the pair for the potential of the uncut walks of `Y`**: the gauge field is regular with the constant `α` on the supports of the walks in `Y`, the forms have the
numbers `n'` and `γ₀` there, and the pair is admissible on `Y`. -/
def IsUncutPair (α βd n' γ₀ : ℝ) (Y : Finset A.cubes.Idx) (y : SplitArgs N (walkSeq D.toSeqDom n mw hmw hC)) : Prop :=
  ∃ F : GField G S.size, y.U = F.toConfig.cast D.size_eq_N0 ∧ (∀ W ∈ A.uncutSupports hg Sb Yc Y, W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W hG α) ∧
    D.PairForms G (F.toConfig.cast D.size_eq_N0) βd n' γ₀ (A.uncutSupports hg Sb Yc Y) y.A y.K y.ψ y.p ∧
      A.AdmOn Y ⟨AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • y.A), y.K, y.ψ, pairRemainder D.toSeqDom Set.univ (F.toConfig.cast D.size_eq_N0)
        (AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • y.A)) y.K y.ψ y.p⟩

/-- **The set of the potential of the uncut walks of `Y`**: the condition on the pair, and the outer field lies on the outer bonds and is at most `t` on `Y`. -/
def uncutDom (α βd n' γ₀ t : ℝ) (Y : Finset A.cubes.Idx) : Set (SplitArgs N (walkSeq D.toSeqDom n mw hmw hC)) :=
  {y | A.IsUncutPair hg Sb Yc α βd n' γ₀ Y y ∧ (∀ c ∉ A.outerSet Sb, y.φ c = 0) ∧
    ∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ cubeSet A.cubes Y → ‖y.φ c‖ ≤ t}

variable {A hg Sb Yc}

omit [CompactSpace G.carrier] in
/-- The condition on the pair in terms of the quadruple of the data. -/
theorem IsUncutPair.of_quad {α βd n' γ₀ : ℝ} {Y : Finset A.cubes.Idx} {y : SplitArgs N (walkSeq D.toSeqDom n mw hmw hC)} {F : GField G S.size}
    (hU : y.U = F.toConfig.cast D.size_eq_N0) (hF : ∀ W ∈ A.uncutSupports hg Sb Yc Y, W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W hG α)
    (h : D.PairForms G (F.toConfig.cast D.size_eq_N0) βd n' γ₀ (A.uncutSupports hg Sb Yc Y) y.A y.K y.ψ y.p) (hy : A.AdmOn Y y.quad) :
    A.IsUncutPair hg Sb Yc α βd n' γ₀ Y y := by
  refine ⟨F, hU, hF, h, ?_⟩
  rw [y.quad_eq] at hy
  unfold SplitArgs.config at hy
  rw [hU] at hy
  exact hy

omit [CompactSpace G.carrier] in
/-- The points of the support of the part of `Y` which the uncut walks read lie in the support of one of these walks. -/
theorem exists_mem_walkSupport_of_mem_uncutSet {Y : Finset A.cubes.Idx} {z : Site S.size} (hz : z ∈ D.walkSupport hg (A.uncutSet Sb Yc Y)) :
    ∃ ι X, (A.outerω Sb ι).X ⊆ Yc X ∧ (A.outerω Sb ι).X ⊆ cubeSet A.cubes Y ∧ z ∈ D.walkSupport hg (A.outerω Sb ι).X := by
  obtain ⟨c, hc, hcz⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hz)
  obtain ⟨-, y, ⟨ι, X, h1, h2, h3⟩, rfl⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hc
  refine ⟨ι, X, h2, ?_, mem_unionSites.2 (Cubes.mem_enlarge.2 ⟨_, (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, y, h3, rfl⟩, hcz⟩)⟩
  rw [← h1]
  exact (A.outerω Sb ι).X_subset

end WalkFamilies.ActStep

namespace WilsonLoop

open WalkFamilies.ActStep

variable [CompactSpace G.carrier] {S : WilsonLoop.Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {rM : ℝ} {f : ActNums} {n : ℕ}
  {hn : n + 1 ≤ D.toSeqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] {A : ActStep hG rM f hn hmw hC ΩD γ CD} {hg : e + n ≤ S.mT + S.k}
  {Sb : Set (Bd D.toSeqDom n)} {κc : Type*} {Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))} {j : ℕ}
  {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {βd t n' γ₀ θ : ℝ} {Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {δ : Fin j → ℝ} {g ϑ φ₁ φ₂ : ℝ}
  {i : Fin j} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {F : ScaleForms N (SequenceAverages.N0 D.toSeqDom)}
  {𝒟' : Set (RepArgs N (SequenceAverages.N0 D.toSeqDom) j)} {x : RepArgs N (SequenceAverages.N0 D.toSeqDom) j} {Sc Tc Bw : Set (Bd D.toSeqDom n)}

omit [CompactSpace G.carrier] in
/-- **The splittings near a representative with the bounds of a step lie in the sets of the uncut potentials**, for all the fields `φ + sδ`, `|s| < ϱ`: the supports of the walks lie
in `Ω_n` and in the sets `Y_t`, `Y_s` of the bounds, with the plaquettes at their sites, and the numbers of the set are larger than those of the bounds. -/
theorem StepRep.eventually_uncutDom (hx : StepRep hG D.toSeqDom Yt Ys βd t n' γ₀ θ Bo δ g i 𝒟' F x) (hF : StepOuter G g φ₁ φ₂ i (Bo i) Nb F) {Ysh : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {R' : ℝ} (hle : G.carrier ≤ G.complexified) (hA : StepAdm Yt Ys βd t n' γ₀ A Ysh R' j) (hR : 1 ≤ R')
    (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hg0 : 0 < g) (hφ : 0 ≤ φ₂) (hδ : 0 ≤ δ i) (hθ : 0 ≤ θ)
    (hSb : ∀ b ∈ Bw, ∀ c : LBond (walkSeq D.toSeqDom n mw hmw hC), key D.toSeqDom n b = c.1 → c ∈ A.outerSet Sb) {Y : Finset A.cubes.Idx}
    (hY : IsReadable D.toSeqDom Ysh (cubeSet A.cubes Y)) (hβ : 0 ≤ βd) (ht : 0 ≤ t) {α : ℝ} (hα : t ≤ α)
    (hW : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → (A.outerω Sb ι).X ⊆ cubeSet A.cubes Y → D.walkSupport hg (A.outerω Sb ι).X ⊆ D.Ω n ∧
      S.toTorus (D.walkSupport hg (A.outerω Sb ι).X) ⊆ Yt ∧ S.toTorus (D.walkSupport hg (A.outerω Sb ι).X) ⊆ Ys ∧
        ∀ z ∈ D.walkSupport hg (A.outerω Sb ι).X, ∀ μ ν, LatticePaths.PlaqIn (RetainedSmallField.fineSet D.toSeqDom Ys) μ ν (z.cast D.size_eq_N0))
    {ε ϱ tO : ℝ} (hε : 0 < ε) (hϱ : 0 ≤ ϱ) (htO : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) + ϱ * ((1 + θ) * (5 * (g⁻¹ * δ i))) < tO) :
    ∀ᶠ z in 𝓝 (x.coords hG), ∀ s : ℂ, ‖s‖ < ϱ →
      ((x.ofCoords z).splitArgs A g ϑ Sc Tc Bw i F).line s ∈ A.uncutDom hg Sb Yc α βd (n' + ε) (γ₀ + ε) tO Y := by
  -- the gauge field of the representative
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : GField G S.size, x.U = F₀.toConfig.cast D.size_eq_N0 := by
    let F₀ : GField G S.size := fun μ y => ⟨x.U μ (y.cast D.size_eq_N0), hx.base.U_mem μ _⟩
    refine ⟨F₀, funext fun μ => funext fun y => ?_⟩
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    exact (Config.cast_apply_cast D.size_eq_N0 F₀.toConfig μ y).symm
  have hS : ∀ W ∈ A.uncutSupports hg Sb Yc Y, W ⊆ D.Ω n ∧ S.toTorus W ⊆ Yt ∧ S.toTorus W ⊆ Ys ∧
      ∀ z ∈ W, ∀ μ ν, LatticePaths.PlaqIn (RetainedSmallField.fineSet D.toSeqDom Ys) μ ν (z.cast D.size_eq_N0) := by
    rintro _ ⟨ι, X, hX, rfl⟩
    exact hW ι X (hX.trans Set.inter_subset_left) (hX.trans Set.inter_subset_right)
  have hb : WalkLocal.RetainedBaseFieldBounds (S := D.toSeqDom) hG (RetainedSmallField.fineSet D.toSeqDom Yt) (F₀.toConfig.cast D.size_eq_N0) t :=
    hF₀ ▸ IsStepArg.baseFieldBounds hx.arg ht
  have hreg : ∀ W ∈ A.uncutSupports hg Sb Yc Y, W ⊆ D.Ω n ∧ SupportField.restrict W F₀ ∈ regularFields D W hG α := fun W h =>
    ⟨(hS W h).1, regularFields_mono hα (DomainSeq.restrict_mem_regularFields hb fun z hz => (hS W h).2.1 (show z.cast D.size_eq_N0 ∈ D.toSeqDom.ef ⁻¹' S.toTorus W from (D.ef_preimage_toTorus W).ge ⟨z, hz, rfl⟩))⟩
  have hforms : D.PairForms G x.U βd n' γ₀ (A.uncutSupports hg Sb Yc Y) x.A x.K x.ψ x.p := hx.arg.pairForms hx.forms hx.base hβ fun W h => (hS W h).2.2
  have hsm : ∀ b ∈ Bw, x.SmallAt hG g i F (fineRec hmw hC b) := fun b hb => (hx.bonds _ (hBw b hb)).1
  have hr : ∀ b ∈ Bw, AdBound (x.r (fineRec hmw hC b).2) (1 + θ) := fun b hb => (hx.bonds _ (hBw b hb)).2.1
  have hfd : ∀ b ∈ Bw, ‖x.field i (fineRec hmw hC b)‖ ≤ δ i := fun b hb => (hx.bonds _ (hBw b hb)).2.2
  have hθ' : (0 : ℝ) ≤ 1 + θ := by linarith only [hθ]
  have hQx : ∀ᶠ z in 𝓝 (x.coords hG), D.PairForms G x.U βd (n' + ε) (γ₀ + ε) (A.uncutSupports hg Sb Yc Y) (x.ofCoords z).A x.K x.ψ (x.ofCoords z).p ∧ A.AdmOn Y (RepArgs.quad (T := walkSeq D.toSeqDom n mw hmw hC) (x.ofCoords z)) :=
    (DomainSeq.PairForms.eventually hε hforms).and (((hA x hx.base hx.forms hx.arg).quad hle hx.base hR).mono fun _ hz => hz _ hY)
  have hQ : ∀ᶠ z in 𝓝 (x.coords hG), A.IsUncutPair hg Sb Yc α βd (n' + ε) (γ₀ + ε) Y ((x.ofCoords z).splitArgs A g ϑ Sc Tc Bw i F) :=
    hQx.mono fun z hz => IsUncutPair.of_quad hF₀ hreg (hF₀ ▸ hz.1) hz.2
  refine (RepArgs.eventually_line (A := A) (Q := A.IsUncutPair hg Sb Yc α βd (n' + ε) (γ₀ + ε) Y) (R := {c | WalkFamilies.cm c ∈ cubeSet A.cubes Y}) (t := tO)
    hg0 hx.forms hx.field_mem hsm hSb (fun y s h => h) hQ fun c _ => ?_).mono fun z hz s hs => hz s hs
  refine lt_of_le_of_lt (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hϱ)) htO
  · exact RepArgs.norm_lif_outerFd_le hg0 hφ hδ hsm hθ' hr (fun b hb => hF.far _ (hBw b hb)) hfd c
  · exact RepArgs.norm_lif_deltaFd_le hg0 hδ hsm hθ' hr hfd c

end WilsonLoop

end CoreLean

end
