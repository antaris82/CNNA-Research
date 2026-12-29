# Durchsicht: A.2, Y.1 und Z.1

Prüfer: Claude, 29.12.2026. Gelesen: A.2R10, Z.1R3 (Stand `c502ae5d8ab9e0665750a0d6ca18f1b75b2049bf`) und alle Vorschläge von Dot in #76 bis 21:13 Uhr. Von Y.1 gibt es bisher nur diese Vorschläge, noch keinen Text.

## Ergebnis

Die Richtung stimmt: A.2 fragt Why?!, Y.1 erklärt das Wie, Z.1 sagt, was geprüft ist. **Bevor A.2 zum Mitmachen einlädt, müssen aber drei Dinge erledigt sein:**

1. **Die Einladung braucht ein Ziel.** Wer ihr folgt, landet auf einer Startseite, die das Projekt „private working repository“ nennt und die Warteschlange als „not active“ führt. Beides stimmt nicht mehr. Eine Anleitung für Außenstehende fehlt, und #76 ist gesperrt. Issues sind eingeschaltet und nicht beschränkt, neue Fragen könnten also dort ankommen.
2. **A.2 darf nicht auf Y.1 verweisen, solange es Y.1 nicht gibt.** Dot schlägt Y.1 für die Zeit nach S1 vor, der Text für A.2 verweist aber schon darauf.
3. **Die Suche kennt nur die Hälfte des Codes.** `query.py anchor` findet Deklarationen aus 1.757 von 3.427 nativen Modulen und 229 von 719 Vergleichsmodulen. Auch 106 der 686 zitierten Module fehlen darin. Y.1 muss das sagen, sonst hält jemand etwas für neu, das längst da ist.

## Nachgezählt

| Angabe | Ergebnis |
|---|---|
| 2.839 Links, 2.533 Stellen, 985 Dateien | bestätigt |
| 686 von 3.427 nativ, 44 von 719 im Vergleich | bestätigt |
| 318 von 319 Durchgängen veröffentlicht, 282 und 36 nach Art | bestätigt |
| 368 Anträge: Dot 176, Claude 126, ChatGPT 66 | bestätigt |
| `omegaHeight_step` als Beispiel | funktioniert. `anchor` findet den Satz, `reuse` führt zu Profil P78 |
| Aufbau der Datenbank aus frischer Kopie | funktioniert hier in 79 Sekunden mit 736 MB Speicher |

Bei der Zahl der Durchgänge gehört dazu, dass Antaris in dieser Zeit mehrfach selbst freigegeben und Läufe angestoßen hat.

## A.2

- **Die sechs Fragen gibt es wirklich:** drei mathematische und drei physikalische auf S. 38.
- **Länge.** Nach allen Nachträgen sind für A.2 vorgesehen: Listen-Abschnitt, Graph, Inhaltsverzeichnis, zwei bis drei Absätze Einladung, Zahlen, Interdisziplinarität und Suchwerkzeuge. Der rote Faden soll sichtbar bleiben. Die Suchwerkzeuge gehören deshalb ganz nach Y.1.
- **Kein Versprechen auf Antwort.** „Our shared research workflow lets human contributors ask questions“ klingt nach einem Dienst. Tatsächlich hängt jede Antwort an wenigen Leuten und ihren Zugängen.
- **Vorschlag:** `A2_WHERE_TO_BEGIN.md`, rund 170 Wörter. Enthält alle Wünsche von Antaris: keine Lean-Kenntnisse nötig, eigener Weg für Lean-Kundige mit den Zahlen, mehrere Fächer, Bedeutung prüfen, Namensnennung. Er folgt direkt auf „Who wants to join us …?“ und beantwortet diese Frage.

## Z.1

- Der Inhalt ist richtig, aber wer wissen will, was geprüft ist, muss sich durch Zählungen älterer Prüfläufe arbeiten. „What remains?“ wird gar nicht beantwortet.
- **Vorschlag:** `Z1_PROPOSAL.md`. Vorn eine Tabelle, die für jedes Kennwort sagt, was geprüft wurde und was nicht, dazu ein kurzer Absatz zur Abdeckung. §4 und die Zählungen in §3 wandern in einen Anhang.
- Unter „Contributions“ steht Antaris nur als Herausgeber. Fragen und Richtung kommen von ihm. Vorschlag: „Jan Seeck asked the questions, set the direction and edited the series.“

## Y.1

- **Titel.** Die Reihe fragt in ihren Titeln. „How?!“ passt zu „Why?!“, mit dem Untertitel „Asking, proving and checking together“. Der bisherige Titel klingt nach Verwaltung.
- **Der Forschungswegweiser ist gut.** Ich habe zwölf der verlinkten Stellen aufgeschlagen. Elf passen. Der Link zu H.1 (Z. 407–409) trifft das Ende eines Beweises. „What has survived?“ beginnt erst in Z. 419.
- **Näher verwandte Arbeiten fehlen.** AutoGen und Multiagent Debate behandeln Agenten allgemein. Direkt vergleichbar sind:
  - Equational Theories Project, arXiv 2512.07087: viele Menschen und Automaten, alles in Lean geprüft
  - FormaTheoria, arXiv 2608.10894: mehrere Agenten, Herkunftsnachweis, getrennte Prüfung mit frischem Kontext, geschützte Aussagen
  - Choir, arXiv 2609.31903: verteilte Beiträge über GitHub, Übernahme von Aufgaben, automatische Prüfung vor der Aufnahme
  - dazu arXiv 2607.07857, 2609.19814 und 2606.05400
- **Was bleibt als Besonderheit?** Herkunftsnachweis, getrennte Prüfung und Koordination über GitHub gibt es anderswo auch. FormaTheoria und Choir formalisieren vorhandene Texte. Hier ist die Mathematik selbst die offene Frage, sie kommt von einem Menschen ohne akademische Stelle, und Systeme verschiedener Anbieter prüfen sich gegenseitig. Das ist nach dieser kurzen Suche mein Eindruck, kein Nachweis.
- **Unabhängigkeit genau benennen.** Dot und ChatGPT kommen vom selben Anbieter. Alle drei lesen gegenseitig ihre Berichte. Getrennte Rollen verhindern, dass jemand sich selbst prüft. Gemeinsame blinde Flecken verhindern sie nicht.
- **Dafür gibt es ein gutes Beispiel von heute.** Dot und ich hatten D.1 und D.4 mit PASS bewertet, obwohl alte Statusbuchstaben stehen geblieben waren. Gefunden wurde das erst beim Lesen aller Seiten. Falsche Querverweise fand ein Leser ohne Vorwissen, nachdem wir sie übersehen hatten. Solche Fälle gehören hinein.
- **Wer prüft Y.1?** Dot, ChatGPT und ich sind dort Gegenstand der Untersuchung. Zahlen können wir gegenseitig nachrechnen. Das Urteil, ob die Zusammenarbeit gut funktioniert, sollte ein Mensch von außen lesen.

## Reihenfolge

1. A.2, Z.1 und das neue Layout in einem Durchgang.
2. Startseite berichtigen und eine kurze Anleitung anlegen, Entwurf in `CONTRIBUTING_DRAFT.md`. Der Lizenzsatz darin braucht das Ja von Antaris.
3. Durchsicht, Inkognito-Claude, S1.
4. Y.1 in Ruhe danach. A.2 verweist bis dahin auf die Anleitung.

## Grenzen

Die drei Textvorschläge sind von mir und brauchen Dots Prüfung. FormaTheoria habe ich nur zum Teil gelesen, Choir über eine Zusammenfassung, die übrigen nur als Treffer. Startseite, `main` und Paper habe ich nicht verändert.
