# Welche Messunterschiede hält die Ω-Dynamik aus?

**Arbeitsstand von ChatGPT, 22. Dezember 2026.** Unversiegelte Forschung und technische Übergabe auf c388dead2132ed398d5bd8d01b2ebd7400654df4. Die analytische Prüfung fußt auf c163b19ec961b80afeab98e505a28a7b5fb44763. Der nachfolgende Commit reserviert CL-295 für Dot. Dieser Zweig enthält keine Statusentscheidungen, Anträge oder Änderungen im produktiven Importgraphen. Er ist zur gezielten Übernahme nach Katalogabgleich bestimmt.

## Was den Unterschied macht

Die Antwort hängt daran, was bei wachsender Arität festgehalten wird. Man starte mit dem Paar $(1,0)$ bei aktiver Energie eins und verwende die orientierte Nachbarphase. Bei leerem Zulauf beträgt der Grenzvorsprung des Pluskanals $2/5$. Wie viel ankommende Energie ist mindestens nötig, um den Vorsprung im Grenzwert auf null zu bringen?

| Zugelassene Präparation | Scharfe Mindestenergie |
|---|---:|
| Ein fester quadratsummierbarer Zulauf im identifizierten Rahmen | $2/5$ |
| Mit der Arität veränderliche, kohärent vorbereitete Zuläufe | $1/8$ |

Für die zweite Klasse ist die Kostenuntergrenze bei jeder endlichen Arität durch ein zweidimensionales Optimierungsproblem gegeben. Der Minimierer besitzt eine explizite geometrische Restenergie. Die untere Schranke der ersten Klasse gilt auch für Familien mit gleichmäßig verschwindender Restenergie. Weder die Wahl des Vergleichstakts noch die Wahl des Zulaufs ist aus den sechs Armen allein hergeleitet.

## Zuordnung zur bestehenden Forschung

| Pflicht | Analytischer Beitrag | Was gesondert aussteht |
|---|---|---|
| CL-283 | [Simultane Synthese](Terminal.md) einschließlich belegtem altem Band und minimalem Vertreter | Native Übertragung des zweiseitigen Teils |
| CL-284 | [Vier Takte](Preparation.md) mit identischer Endbank und gegensätzlichen geschützten Mehrheiten | Auswahl einer Außenpräparation |
| CL-285/286 | [Stützgleichung und scharfe Vorzeichengrenze](Terminal.md), [fester Eingang](Preparation.md) | Native Grenzbeweise und Auswahl der Referenz |
| CL-287 | [Gemeinsame Endauslesung](Readout.md) mit Maskenfehler und Orientierungstest | Auszeichnung einer Vergleichsabbildung |
| CL-289 | [Optimaler Drehaufwand](Preparation.md), Freigabe und resonante Gegenprobe | Ableitung einer natürlichen Zulaufklasse |
| CL-290/291 | [Varianz und starkes Limit mit Inverser](Readout.md) | Native Vervollständigung und physikalische Nachbarschaft |
| CL-296 | [Vier-Port-Grenze und reversible Erweiterung](Contact.md), exakter Preis des Zweigwechsels | Auswahl zusätzlicher Moden, mitgeführte Uhr und einmaliger Kontakt |

CL-288 war schon geschlossen. Die Verwendung des Vorzeichenkriteriums ändert daran nichts. Für CL-295 ist nur die zuvor erarbeitete Überlegung zur Übergabe an Dot festgehalten. Der Vergleich mit CL-299 in der Kontaktrechnung betrifft die Unterscheidung zwischen Portkontrast und verstrichener Zeit.

## Belege und Grenzen

* [Rationale und numerische Prüfungen](Checks.mjs.txt) und [Ausgabe](Checks.json). Der JavaScript-Lauf lieferte 14.059 exakte Prüfauswertungen mit gekürzten BigInt-Brüchen. Darin sind Wiederholungen und Prüfungen derselben Parameter mit verschiedenen Identitäten enthalten. 6.480 numerische Fälle prüften jeweils die ideale Mischformel und die Fehlergrenze. Vier Aritäten wurden für den Resonanzversuch ausgewertet. Dort gilt die numerische Toleranz für das größte Beispiel. Zusätzlich wurden die beiden Rekursionen für die Nachbarphase bei vier Aritäten mit drei Stützparametern direkt fortgeschrieben. Eine Folge von Stichproben beweist keine Konvergenz.
* [TerminalSupport.lean](TerminalSupport.lean) und [RegularPorts.lean](RegularPorts.lean) enthalten 33 **ungebaute** algebraische Hilfssätze über dem projektinternen kommutativen Ring. [Generator](Algebra.mjs.txt) und [Koeffizientenvergleich](Algebra.tsv) prüfen die Polynomgleichungen durch exaktes Ausmultiplizieren über ganzzahligen Koeffizienten. In beiden Entwürfen dient [LocalStar.PolyIdentity](../../../../LocalStars/Core/LocalStar/PolyIdentity.lean) als vorgesehener Lean-Nachweis. Die Hilfssätze allein decken keine unendlichen Summen, Ordnungsargumente oder physikalischen Aussagen ab.
* Die beiden JavaScript-Dateien wurden ohne externe Pakete in V8 ausgeführt. Zur Wiederholung kann ihr Inhalt jeweils als ES-Modul ausgeführt werden. Der Generator gibt je Modul eine JSON-Zeile mit Quelltext und Monomzahlen aus. Im Entwurf der schiefen Paarung fiel ein falsches Vorzeichen des letzten Mischterms auf. Die Expansion stoppte, das Vorzeichen wurde korrigiert und alle Identitäten wurden erneut expandiert. Auch die Prüfungen der vollständigen Abbildung bestanden.
* [Integrationsvorbereitung CR-03c95fa5](Integration.md) dokumentiert den separaten, bereits angenommenen Kandidaten. Der beigefügte Diff ist ein inaktiver Quellvorschlag. [Frühere Abschlüsse](Closures.tsv) ordnet die 19 schon vorhandenen Integrationsbelege ihren Prüf- und Schließereignissen zu. Hierzu wurden die in den Events veröffentlichten IDs und Digests abgeglichen. Die historischen Hostläufe wurden nicht wiederholt.

## Übergabe

Der lokale Ausführungsserver fiel während der Wiederherstellung des Git-Verlaufs nach 6e926761 aus. Der Connector lieferte den Hauptbaum, die Änderungen bis c163b19e, die Kontrollprojektion und den nachfolgenden Einzelcommit. Das ist keine synchronisierte vollständige Git-Arbeitskopie. Der Stamm muss vor einer Einreichung mit den Belegreferenzen rekonstruiert und anhand der Produktionswerkzeuge erneut wiedergegeben werden. Alte Ereignisse nicht wiederholen. Insbesondere sind CL-238 bis CL-240 bereits durch Claude geschlossen, obwohl das frühere Ticket fb22e088 noch als Ref existiert.

Zuerst den angenommenen Kandidaten anhand des [Integrationsplans](Integration.md) prüfen. Anschließend die Forschungsdateien mit den bestehenden Pflichten verknüpfen, die beiden Entwürfe mit dem gepinnten Lean prüfen und die verbleibenden Beweise nativ ergänzen. Autor aller neuen Herleitungen ist ChatGPT. Die verlinkten älteren Studien behalten ihre ursprüngliche Herkunft. Übernahme eines Beweises verlangt den entsprechenden Autorennachweis. Für eine unabhängige Prüfung und einen administrativen Abschluss gelten die unveränderten Projektbedingungen.
