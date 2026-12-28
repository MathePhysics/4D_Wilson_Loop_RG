module

public import CoreLean.WilsonLoop.Core.OpenArgs
public import CoreLean.WilsonLoop.Core.PartsBoundary

@[expose] public section

/-!
# Open domains of the boundary terms

The domain of a new boundary term consists of the arguments all of whose transforms by `G` with an admissible rotation, and their conjugates, lie in the sets on which the
parts are defined. The group `G` is compact, so that the domain is open if these sets are.

* `BdArgs.IsRelOpen.conj`, `BdArgs.IsRelOpen.forall_gauge`: the arguments whose conjugates, or whose transforms in the normal form, lie in an open set.
* `BoundaryFamily.hasOpenDomains_ofParts`: the domains of the family of a sum of parts are open.
-/

open Finset Filter

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)} {P : Type*} {Rb : Fin j → Set (Fin 4 × Site n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace BdArgs

/-- The complex vector space which contains the arguments. -/
abbrev Ambient (N n j : ℕ) [NeZero n] (Y : Finset (Site n)) : Type := PairOn.Ambient N Y × (Site n → Matrix (Fin N) (Fin N) ℂ) × (Fin j → Form1 N n)

/-- The conjugation is continuous in the ambient space at the arguments. -/
theorem tendsto_conj (t : BdArgs N n j Y) : Tendsto (fun a : Ambient N n j Y =>
    ((((fun b => Ring.inverse (star (a.1.1 b)), fun b => star (a.1.2 b)), fun x => Ring.inverse (star (a.2.1 x)), fun i μ x => star (a.2.2 i μ x)) : Ambient N n j Y)))
      (𝓝 t.embed) (𝓝 t.conj.embed) := by
  have h1 : ∀ x, Tendsto (fun a : Ambient N n j Y => Ring.inverse (star (a.2.1 x))) (𝓝 t.embed) (𝓝 (conjU (t.2.1 x) : Mat)) := fun x => by
    rw [show ((conjU (t.2.1 x) : GLN) : Mat) = Ring.inverse (star (t.2.1 x : Mat)) from (Ring.inverse_unit (star (t.2.1 x))).symm]
    have h2 : ContinuousAt Ring.inverse (star (t.2.1 x : Mat)) := NormedRing.inverse_continuousAt (star (t.2.1 x))
    exact h2.tendsto.comp ((continuous_star.comp ((continuous_apply x).comp (continuous_fst.comp continuous_snd))).tendsto t.embed)
  exact ((PairOn.tendsto_conj t.1).comp (continuous_fst.tendsto t.embed)).prodMk_nhds ((tendsto_pi_nhds.2 h1).prodMk_nhds
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun x =>
      (show Continuous fun a : Ambient N n j Y => star (a.2.2 i μ x) by fun_prop).tendsto t.embed))

/-- The set of the arguments whose conjugates lie in an open set is open. -/
theorem IsRelOpen.conj {D : Set (BdArgs N n j Y)} (hD : IsRelOpen G Set.univ D) : IsRelOpen G Set.univ {t | t.conj ∈ D} := by
  intro t ht hc
  refine ((tendsto_conj t).eventually (hD _ ht hc.conj)).mono fun a ha t' e hc' _ => ha t'.conj ?_ hc'.conj (Set.mem_univ _)
  rw [← e]
  exact Prod.ext (Prod.ext (funext fun b => PairOn.coe_conj_U t'.1 b) rfl) (Prod.ext (funext fun x => (Ring.inverse_unit (star (t'.2.1 x))).symm) rfl)

/-- The gauge transformation in the ambient space. -/
def gaugeAmbient (u : Site n → GLN) (a : Ambient N n j Y) : Ambient N n j Y :=
  (PairOn.gaugeAmbient u a.1, fun x => (u x : Mat) * a.2.1 x, fun i μ x => (u x : Mat) * a.2.2 i μ x * (((u x)⁻¹ : GLN) : Mat))

theorem embed_gauge (u : Site n → GLN) (t : BdArgs N n j Y) : (t.gauge u).embed = gaugeAmbient u t.embed := rfl

theorem continuous_gaugeAmbient : Continuous fun p : Ambient N n j Y × (Site n → GLN) => gaugeAmbient p.2 p.1 := by
  have h1 : ∀ x, Continuous fun p : Ambient N n j Y × (Site n → GLN) => (p.2 x : Mat) := fun x => Units.continuous_val.comp ((continuous_apply x).comp continuous_snd)
  have h2 : ∀ x, Continuous fun p : Ambient N n j Y × (Site n → GLN) => (((p.2 x)⁻¹ : GLN) : Mat) := fun x =>
    Units.continuous_coe_inv.comp ((continuous_apply x).comp continuous_snd)
  refine Continuous.prodMk ?_ (Continuous.prodMk (continuous_pi fun x => (h1 x).mul ?_) (continuous_pi fun i => continuous_pi fun μ => continuous_pi fun x => ((h1 x).mul ?_).mul (h2 x)))
  · exact PairOn.continuous_gaugeAmbient.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  · fun_prop
  · fun_prop

open Classical in
/-- The normal form in the ambient space. -/
def normalAmbient (W : Finset (Site n)) (Rb : Fin j → Set (Fin 4 × Site n)) (a : Ambient N n j Y) : Ambient N n j Y :=
  ((fun b => if b.1 ∈ bondsIn (Y ∩ W) then a.1.1 b else 1, fun b => if b.1 ∈ bondsIn (Y ∩ W) ∧ b.1 ∈ innerBondsIn (Y ∩ W) then a.1.2 b else 0),
    fun x => if x ∈ Y then a.2.1 x else 1, fun i μ x => if (μ, x) ∈ Rb i then a.2.2 i μ x else 0)

theorem embed_normal (t : BdArgs N n j Y) : (t.normal W Rb).embed = normalAmbient W Rb t.embed := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) rfl) (Prod.ext (funext fun x => ?_) rfl)
  · exact apply_ite (fun g : GLN => (g : Mat)) _ _ _
  · exact apply_ite (fun g : GLN => (g : Mat)) _ _ _

theorem continuous_normalAmbient : Continuous (normalAmbient (N := N) (Y := Y) W Rb) := by
  classical
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun b => ?_) (continuous_pi fun b => ?_)) (Continuous.prodMk (continuous_pi fun x => ?_)
    (continuous_pi fun i => continuous_pi fun μ => continuous_pi fun x => ?_))
  · exact continuous_if_const _ (fun _ => by fun_prop) fun _ => continuous_const
  · exact continuous_if_const _ (fun _ => by fun_prop) fun _ => continuous_const
  · exact continuous_if_const _ (fun _ => by fun_prop) fun _ => continuous_const
  · exact continuous_if_const _ (fun _ => by fun_prop) fun _ => continuous_const

/-- **The arguments all of whose transforms by `G` with an admissible rotation have their normal form in an open set** form an open set, since `G` is compact; the set of
the admissible rotations is closed. -/
theorem IsRelOpen.forall_gauge (hG : G.LieInput) (hGc : IsClosed G.mats) (hc : G.carrier ≤ G.complexified) {D : Set (BdArgs N n j Y)} (hD : IsRelOpen G Set.univ D)
    {ad : Set (Site n → GLN)} (had : IsClosed ad) :
    IsRelOpen G Set.univ {t : BdArgs N n j Y | ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ ad → (t.gauge u).normal W Rb ∈ D} := by
  intro t ht htc
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have hcg : ∀ {t' : BdArgs N n j Y}, t'.Complexified G → ∀ {u : Site n → GLN}, (∀ x, u x ∈ G.carrier) → ((t'.gauge u).normal W Rb).Complexified G := fun h u hu =>
    Complexified.normal (h.1.gauge hG fun x => hc (hu x)) (fun x => G.complexified.mul_mem (hc (hu x)) (h.2.1 x)) fun i μ x _ => GaugeGroup.Ad_mem_lieC hG (hc (hu x)) (h.2.2 i μ x)
  have hK : IsCompact (Set.pi Set.univ fun _ : Site n => (G.carrier : Set GLN)) := isCompact_univ_pi fun _ => isCompact_iff_compactSpace.2 inferInstance
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := t.embed)
    (P := fun a u => (∀ x, u x ∈ G.carrier) → ∀ t' : BdArgs N n j Y, t'.embed = a → t'.Complexified G → u * t'.2.1 ∈ ad → (t'.gauge u).normal W Rb ∈ D) fun u hu => by
      have hu' : ∀ x, u x ∈ G.carrier := fun x => hu x (Set.mem_univ x)
      by_cases hua : u * t.2.1 ∈ ad
      · have h2 := hD _ (ht u hu' hua) (hcg htc hu')
        rw [embed_normal, embed_gauge] at h2
        refine ((continuous_normalAmbient.comp continuous_gaugeAmbient).tendsto (t.embed, u) |>.eventually h2).mono fun p hp hpu t' e hc' _ => ?_
        refine hp _ ?_ (hcg hc' hpu) (Set.mem_univ _)
        rw [embed_normal, embed_gauge, e]
        rfl
      · -- the rotation is not admissible near the point
        have hind : Topology.IsInducing fun r : Site n → GLN => fun x => (r x : Mat) := Topology.IsInducing.piMap fun _ => Units.isOpenEmbedding_val.isInducing
        have h2 : ∀ᶠ q : (Site n → GLN) × (Site n → GLN) in 𝓝 (t.2.1, u), q.2 * q.1 ∉ ad :=
          (continuous_snd.mul continuous_fst).continuousAt.eventually (had.isOpen_compl.mem_nhds hua)
        rw [nhds_prod_eq, eventually_prod_iff] at h2
        obtain ⟨pa, h3, pb, h4, h5⟩ := h2
        rw [hind.nhds_eq_comap, eventually_comap] at h3
        have h6 : ∀ᶠ a in 𝓝 t.embed, ∀ r : Site n → GLN, (fun x => (r x : Mat)) = a.2.1 → pa r :=
          ((show Continuous fun a : Ambient N n j Y => a.2.1 by fun_prop).tendsto t.embed).eventually h3
        rw [nhds_prod_eq]
        refine (h6.prod_mk h4).mono fun p hp _ t' e _ hua' => absurd hua' (h5 (hp.1 _ ?_) hp.2)
        rw [← e]
        rfl
  exact h1.mono fun a ha t' e hc' _ u hu hua => ha u (fun x _ => hu x) hu t' e hc' hua

end BdArgs

namespace BoundaryFamily

variable {π : CubeGrid n} {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)} {w k : ℕ}
  {adm : Finset π.Idx → Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {ι : Finset π.Idx → Type*} {s : (X : Finset π.Idx) → Finset (ι X)}
  {Dat : (X : Finset π.Idx) → ι X → ScaleForms N n → P → Set (BdArgs N n j (geo.support w k X))}
  {val : (X : Finset π.Idx) → ι X → ScaleForms N n → P → BdArgs N n j (geo.support w k X) → ℂ} {𝒟 : Set (Finset π.Idx)}

/-- **The domains of the family of a sum of parts are open** if the sets of the parts are. -/
theorem hasOpenDomains_ofParts (hG : G.LieInput) (hGc : IsClosed G.mats) (hc : G.carrier ≤ G.complexified) (hadm : ∀ X ∈ 𝒟, IsClosed (adm X))
    (hD : ∀ X ∈ 𝒟, ∀ i ∈ s X, ∀ F p, BdArgs.IsRelOpen G Set.univ (Dat X i F p)) :
    (ofParts G Ω ρ geo S w k W adm s Dat val).HasOpenDomains G 𝒟 Ω ρ geo S adm := by
  intro X hX F p
  have h1 : ∀ F p, BdArgs.IsRelOpen G Set.univ {t : BdArgs N n j (geo.support w k X) | ∀ i ∈ s X, t ∈ Dat X i F p} := fun F p t ht hc' =>
    ((Filter.eventually_all_finset (s X)).2 fun i hi => hD X hX i hi F p t (ht i hi) hc').mono fun a ha t' e h h' i hi => ha i hi t' e h h'
  have h2 := ((h1 (cutForms j F) p).inter (h1 (conjForms (cutForms j F)) p).conj).forall_gauge (W := W) (Rb := readBonds geo S w k X) hG hGc hc (hadm X hX)
  exact fun t ht htc => (h2 t ht.2.2.2 htc).mono fun a ha t' e hc' hC => ⟨hC.1, hC.2.1, hC.2.2, ha t' e hc' (Set.mem_univ _)⟩

end BoundaryFamily

end CoreLean.WilsonLoop

end
