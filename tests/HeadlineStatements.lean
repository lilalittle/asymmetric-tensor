import AsymmetricTensor
import Lean

/-!
# Headline statements: what each abstract claim's Lean declaration assumes (issue #33)

One `#headline` line per claim in the Preprint abstract (lines 88–94 of
`Asymmetric Tensor Preprint.tex`). Each line names the declaration that carries
the claim and records two things that this file recomputes from the elaborated
statement on every build:

* `hyps`: the number of hypotheses, meaning binders whose type is a `Prop`.
* `kind`: one of four classes, decided by the first rule that matches:
  1. `unit bookkeeping` — the statement mentions `UnitDim`.
  2. `dyn_state` — the statement reaches the opaque `dyn_state` through
     library definitions.
  3. `identity` — every hypothesis is a sign or non-degeneracy side condition
     (`≠`, `<`, `≤`, `>`, `≥`).
  4. `conditional` — at least one hypothesis is a premise of another form,
     usually an equation that carries the physics.

If an edit to the library changes a count or a class, this file fails to build,
so the table in `docs/headline-statements.md` cannot silently drift.
`scripts/headline_statements.py` regenerates that table from the build output.

A green build certifies the statements below exactly as written. It does not
certify that a premise holds physically, or that the manuscript's wording
matches the Lean statement.
-/

open Lean Elab Command Meta

namespace HeadlineStatements

/-- Head constants that mark a sign or non-degeneracy side condition. -/
def sideConditionHeads : List Name := [``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge]

def isSideCondition (t : Expr) : Bool :=
  match t.consumeMData.getAppFn.constName? with
  | some n => sideConditionHeads.contains n
  | none => false

/-- Library constants (namespace `AsymmetricTensor`) used in `e`. -/
def libraryConsts (e : Expr) : List Name :=
  e.getUsedConstants.toList.filter (fun n => (`AsymmetricTensor).isPrefixOf n)

/-- Is `target` reachable from `start` through library definitions? -/
partial def reaches (env : Environment) (target : Name) (start : List Name) : Bool :=
  go start {}
where
  go : List Name → NameSet → Bool
  | [], _ => false
  | n :: rest, seen =>
    if n == target then true
    else if seen.contains n then go rest seen
    else
      let next := match env.find? n with
        | some (.defnInfo d) => libraryConsts d.value
        | _ => []
      go (next ++ rest) (seen.insert n)

/-- Library definitions (not theorems) that the statement mentions. -/
def modelObjects (env : Environment) (e : Expr) : List Name :=
  (libraryConsts e).filter fun n =>
    match env.find? n with
    | some (.defnInfo _) | some (.opaqueInfo _) => true
    | _ => false

structure Row where
  hyps : Nat
  side : Nat
  models : List Name
  kind : String

def analyse (name : Name) : MetaM Row := do
  let env ← getEnv
  let info ← getConstInfo name
  let ty := info.type
  let (hyps, side) ← forallTelescope ty fun xs _ => do
    let mut hyps := 0
    let mut side := 0
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        hyps := hyps + 1
        if isSideCondition t then side := side + 1
    return (hyps, side)
  let models := modelObjects env ty
  let kind :=
    if (libraryConsts ty).contains `AsymmetricTensor.UnitDim then "unit bookkeeping"
    else if reaches env `AsymmetricTensor.dyn_state (libraryConsts ty) then "dyn_state"
    else if hyps == side then "identity"
    else "conditional"
  return { hyps, side, models, kind }

def shortName (n : Name) : String :=
  (n.replacePrefix `AsymmetricTensor .anonymous).toString

/-- `#headline "claim" decl hyps N kind "class"` checks one row and prints it. -/
elab "#headline " claim:str decl:ident " hyps " n:num " kind " k:str : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let row ← liftTermElabM <| analyse name
  let env ← getEnv
  let modName := match env.getModuleIdxFor? name with
    | some idx => (env.header.moduleNames[idx.toNat]!).toString
    | none => "?"
  if row.hyps != n.getNat || row.kind != k.getString then
    throwError "{shortName name}: expected hyps {n.getNat}, kind {k.getString}; \
      the elaborated statement has hyps {row.hyps} ({row.side} side conditions), kind {row.kind}"
  let models := if row.models.isEmpty then "none"
    else ", ".intercalate (row.models.map fun m => s!"`{shortName m}`")
  logInfo m!"HEADLINE|{claim.getString}|`{shortName name}`|{modName}|{row.hyps}|\
    {row.hyps - row.side}|{models}|{row.kind}"

end HeadlineStatements

open AsymmetricTensor

#headline "constructs the primary tensor" tensor_decomposition_proven hyps 0 kind "identity"
#headline "Schwinger limit fixes the eigenvalues"
    schwinger_limit_eigenvalues hyps 2 kind "conditional"
#headline "transverse eigenvalues are real exactly without spin"
    transverse_eigenvalues_are_real_iff_no_spin hyps 0 kind "identity"
#headline "Lie derivative bridge: boost residual"
    lie_derivative_boost_residual_bridge hyps 7 kind "conditional"
#headline "Lie derivative bridge: translation"
    lie_derivative_translation_bridge hyps 1 kind "conditional"
#headline "antisymmetric part is traceless" trace4x4_U_anti_zero hyps 0 kind "identity"
#headline "interaction hierarchy: gravity" interaction_hierarchy_gravity hyps 0 kind "identity"
#headline "interaction hierarchy: weak" interaction_hierarchy_weak hyps 2 kind "conditional"
#headline "interaction hierarchy: strong" interaction_hierarchy_strong hyps 3 kind "conditional"
#headline "interaction hierarchy: electromagnetism"
    interaction_hierarchy_em hyps 4 kind "conditional"
#headline "fundamental force limit" fundamental_force_limit hyps 2 kind "conditional"
#headline "geometric Navier-Stokes" geometric_navier_stokes hyps 1 kind "dyn_state"
#headline "Navier-Stokes momentum conservation"
    navier_stokes_momentum_conservation hyps 1 kind "dyn_state"
#headline "kinematic Navier-Stokes in Clebsch form (eq. 46)"
    kinematic_navier_stokes_clebsch_eq46 hyps 8 kind "conditional"
#headline "orthogonal mass extraction" orthogonal_mass_extraction hyps 3 kind "conditional"
#headline "tensor vacuum expectation value origin" tensor_vev_origin hyps 1 kind "conditional"
#headline "cavitation Schwarzschild radius"
    cavitation_schwarzschild_radius hyps 4 kind "conditional"
#headline "cosmological constant derivation"
    cosmological_constant_derivation hyps 3 kind "conditional"
#headline "topological (Planck) yield limit" topological_yield_limit hyps 3 kind "conditional"
#headline "Compton cavitation phase lock"
    topological_phase_lock_cavitation hyps 3 kind "conditional"
#headline "Compton and Schwarzschild scales intersect (units)"
    unit_section8_compton_schwarzschild_intersection hyps 0 kind "unit bookkeeping"
#headline "baryonic Tully-Fisher relation"
    baryonic_tully_fisher_derivation hyps 4 kind "conditional"
#headline "galactic annulus boundary value gives BTFR"
    galactic_annulus_boundary_value_btfr hyps 8 kind "conditional"
#headline "cosmological redshift ratio" cosmological_redshift_ratio hyps 5 kind "conditional"
#headline "covariant conservation" covariant_conservation hyps 0 kind "dyn_state"
