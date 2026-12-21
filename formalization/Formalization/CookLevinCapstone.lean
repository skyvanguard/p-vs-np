-- CookLevinCapstone: objetivo parqueado de la hoja de ruta (notes/10,
-- paso 4): una maquina determinista que calcula encodeSym en tiempo
-- polinomico. Se enuncia aqui con su firma completa, como definicion
-- de Prop (no como sorry en un Solution), para que el resto de la
-- estructura pueda avanzar y referenciarlo mientras se construyen
-- los subobjetivos. Ver notes/07-registro-de-decisiones.md (entrada
-- 27) y notes/11-auditoria-modelos.md (ronda 18). Sin Mathlib.

import Formalization.CookLevinAlgebra
import Formalization.MachineTimeDefs

namespace PvsNP

/-- Objetivo parqueado: existe una maquina determinista Menc que,
    desde cualquier cinta inicial (con cabezal 0 en la medida
    PolyTimeBound), escribe encodeSym Msrc input (Tbound input.length)
    en a lo sumo t 0 input.length pasos, con t polinomica. El
    cabezal final h y la longitud exacta lb son existenciales: el
    enunciado no fija la cinta de trabajo intermedia, solo la
    transformacion de entrada a salida. Tbound tambien es polinomica
    (la hipotesis de NP_Language bajo la que encode_length_le_pow
    acota el tamano). -/
def EncodeComputesGoal : Prop :=
  ∃ (Msrc : Machine) (Tbound : Nat → Nat) (Menc : Machine)
      (h lb t : Nat → Nat → Nat),
    Menc.Valid ∧ Deterministic Menc ∧ PolyTimeBound Tbound ∧
      PolyTimeBound (fun n => t 0 n) ∧
      ComputesInSteps (fun _ => True) Menc
        (fun _ input => encodeSym Msrc input (Tbound input.length))
        h lb t

/-- Lo que el objetivo parqueado entregaria de inmediato: una
    cota polinomica de pasos desde cabezal 0 para la maquina que
    calcula encodeSym. -/
theorem EncodeComputesGoal_imp_polyTimeBound (hgoal : EncodeComputesGoal) :
    ∃ t : Nat → Nat → Nat, PolyTimeBound (fun n => t 0 n) := by
  obtain ⟨_Msrc, _Tbound, _Menc, _h, _lb, t, _hvalid, _hdet, _hTbound, ht, _hspec⟩ := hgoal
  exact ⟨t, ht⟩

/- Subobjetivos pendientes para cerrar EncodeComputesGoal:
    1. Cota polinomica del numero total de literales de encode
       (encodeSym_length lo reduce a la suma de longitudes de
       clausulas; encode_length_le_pow acota solo el numero de
       clausulas). Pendiente de analisis por familia.
    2. Contadores de indices stateVar / headVar / symVar sobre la
       cinta (aritmetica de offsets en unary/binary).
    3. Generacion de exactlyOne sobre listas de variables.
    4. Filtro hasTransitionB en transitionClauses (decidible por
       checkTransition_decides, con su coste Tm explicito).
    5. Composicion de las 8 familias con ComputesInSteps.compose.
    La interfaz ComputesInSteps (CookLevinAlgebra) y las instancias
    de writeListMachine, appendMachine y scanRightMachine ya estan
    probadas; checkTransitionMachine esta empaquetada como decisor
    (checkTransition_decides). -/

end PvsNP
